/-
Copyright (c) 2026 Stefan Szeider. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Szeider
-/
import Lean
import Std
import PBCatcher.PseudoBoolean

/-!
# VeriPB Proof Verification

Parser and metaprogram for VeriPB kernel-format proofs. This module parses
DIMACS CNF, OPB and VeriPB proof files, constructs proof terms using the
soundness lemmas from `PseudoBoolean.lean`, and produces Lean theorems.

## Parsed proof format

The parser accepts every statement that `veripb --elaborate` (VeriPB 3.0.1)
writes, see `ProofStep`. Parsing a statement does not mean that a checker
accepts it: the reflection checker (`Reflect.lean`) and the Expr-level
builder below support a subset and reject the rest.

## Variable names

A variable `x<N>` (decimal `N ≥ 1` without leading zeros) has index `N - 1`.
Every other name gets an index from a `VarTable`: the OPB parser assigns
named variables the indices above the largest `x<N>` index in order of first
appearance, and the proof parser assigns a fresh index (one above the
formula's variables and every `x<N>` of the proof; the count then grows) to
a name that first appears in a `red`/`dom` constraint or witness, a
checked-deletion witness, an order variable declaration, or a `sol`/`soli`
assignment (VeriPB adds unknown names there too). An unknown name anywhere
else is a parse error. The parser
rewrites every variable to the canonical string `x<idx+1>`, so the
downstream converters (`opbLitToPB`, `parseSubstPairs`) only see `x<N>`.

## Main definitions

* `PBCatcher.parseDimacs` — DIMACS CNF parser
* `PBCatcher.parseOPBNamed` / `PBCatcher.parseOPB` — OPB parser
* `PBCatcher.parseVeriPBProofWith` / `PBCatcher.parseVeriPBProof` — kernel proof parser
* `veripb_proof` — command that registers a kernel-verified theorem
* `from_veripb` — term elaborator for inline CNF/proof strings
* `veripb_proof_file` — command that loads CNF/proof from files
* `from_veripb_file` — term elaborator with file loading
-/

namespace PBCatcher

/-! ### Variable table -/

/-- Indices of the variables that are not written `x<N>`. `owned` is the set
of indices held by such names; `numVars` is one above the largest index in
use (by a name or by an `x<N>` seen so far). -/
structure VarTable where
  names : Std.HashMap String Nat := {}
  owned : Std.HashSet Nat := {}
  numVars : Nat := 0

/-- Build a table from `(name, index)` pairs and a variable count. -/
def VarTable.ofList (names : List (String × Nat)) (numVars : Nat) : VarTable :=
  names.foldl (init := { numVars := numVars }) fun t (n, i) =>
    { names := t.names.insert n i, owned := t.owned.insert i,
      numVars := max t.numVars (i + 1) }

/-- The named variables as `(name, index)` pairs sorted by index. -/
def VarTable.toList (t : VarTable) : List (String × Nat) :=
  t.names.toList.mergeSort fun a b => a.2 ≤ b.2

/-- Byte `i` of `s`'s UTF-8 encoding (`0` if out of range). -/
@[inline] def byteAt (s : String) (i : Nat) : UInt8 :=
  if h : i < s.utf8ByteSize then
    s.getUTF8Byte ⟨i⟩ (by simpa [String.Pos.Raw.lt_iff] using h)
  else 0

/-- `s` without its first `k` bytes is `x<N>` with `N ≥ 1` written in
decimal without leading zeros: `some (N-1)`. -/
def canonXIndexAt? (s : String) (k : Nat) : Option Nat := Id.run do
  let n := s.utf8ByteSize
  -- 120 = 'x', 48..57 = '0'..'9'
  if k + 2 > n || byteAt s k != 120 then return none
  let b := byteAt s (k + 1)
  if b < 49 || b > 57 then return none
  let mut v := 0
  for i in [k + 1:n] do
    let b := byteAt s i
    if b < 48 || b > 57 then return none
    v := v * 10 + (b - 48).toNat
  return some (v - 1)

/-- `x<N>` with `N ≥ 1` written in decimal without leading zeros: `some (N-1)`. -/
@[inline] def canonXIndex? (name : String) : Option Nat := canonXIndexAt? name 0

/-- Canonical name of variable index `i`. -/
@[inline] def canonVarName (i : Nat) : String := s!"x{i + 1}"

/-- A proof-file variable name: at least two characters, starting with an
ASCII letter, `_` or `$` (VeriPB auxiliary variables). -/
def isVarName (s : String) : Bool :=
  -- the first character is ASCII, so two bytes mean two characters
  s.utf8ByteSize ≥ 2 &&
  (let c := s.front; c.isAlpha || c == '_' || c == '$')

/-- A nonempty string of decimal digits `[0-9]+`. -/
def isDecDigits (s : String) : Bool := !s.isEmpty && s.all Char.isDigit

/-- The bytes of `s` from byte `k` on are a nonempty run of decimal digits:
their value (one pass over the bytes). -/
def digitsValAt? (s : String) (k : Nat) : Option Nat := Id.run do
  let n := s.utf8ByteSize
  if k ≥ n then return none
  let mut v := 0
  for i in [k:n] do
    let b := byteAt s i
    -- 48..57 = '0'..'9'
    if b < 48 || b > 57 then return none
    v := v * 10 + (b - 48).toNat
  return some v

/-- Parse an integer token `[+-]?[0-9]+`. -/
def intTokenVal? (s : String) : Option Int :=
  -- 43 = '+', 45 = '-'
  let b := byteAt s 0
  if b == 43 then (digitsValAt? s 1).map Int.ofNat
  else if b == 45 then (digitsValAt? s 1).map fun v => -(Int.ofNat v)
  else (digitsValAt? s 0).map Int.ofNat

/-- Parse a natural number token `[0-9]+`. -/
def natTokenVal? (s : String) : Option Nat := digitsValAt? s 0

/-! ### Tokenizer

Byte-level scanner over the UTF-8 encoding of the input. Tokens are maximal
runs of bytes other than space, tab, CR, LF and `;`; a `;` is always a token
of its own. Comments are skipped:
* `%` up to the end of the line, anywhere (VeriPB 3);
* with `dimacsComments` (DIMACS input only), a line whose first non-blank
  byte is `c` followed by a blank or the end of the line.
All separators are ASCII, so they never occur inside a multi-byte UTF-8
sequence; token boundaries are therefore character boundaries and every
extracted token is a valid UTF-8 string. -/

@[inline] private def isBlankByte (b : UInt8) : Bool :=
  b == 32 || b == 9 || b == 13

@[inline] private def isSepByte (b : UInt8) : Bool :=
  isBlankByte b || b == 10 || b == 59 || b == 37

/-- Tokenize a string: split on blanks, separate semicolons, drop comments. -/
def tokenize (s : String) (dimacsComments : Bool := false) : Array String := Id.run do
  let n := s.utf8ByteSize
  let mut toks : Array String := Array.mkEmpty (n / 3)
  let mut i := 0
  while i < n do
    -- line start: skip blanks, detect comment lines
    let mut j := i
    while j < n && isBlankByte (byteAt s j) do j := j + 1
    let b := byteAt s j
    -- 37 = '%', 99 = 'c'
    let isComment := j < n && (b == 37 ||
      (dimacsComments && b == 99 &&
        (j + 1 ≥ n || isBlankByte (byteAt s (j + 1)) || byteAt s (j + 1) == 10)))
    let mut k := j
    if isComment then
      while k < n && byteAt s k != 10 do k := k + 1
    else
      while k < n do
        let c := byteAt s k
        if c == 10 then break
        else if c == 37 then
          -- `%` comment up to the end of the line
          while k < n && byteAt s k != 10 do k := k + 1
        else if isBlankByte c then k := k + 1
        else if c == 59 then
          toks := toks.push ";"
          k := k + 1
        else
          let start := k
          k := k + 1
          while k < n && !isSepByte (byteAt s k) do k := k + 1
          toks := toks.push (String.Pos.Raw.extract s ⟨start⟩ ⟨k⟩)
    i := k + 1
  return toks

/-! ### One token at a time

The proof parser reads the certificate one token at a time instead of
building the array `tokenize s` first, so that it never holds more than one
token. `tokenStart` and `tokenStop` find the next token with the rules of
`tokenize` without `dimacsComments` (the scanning loop of `tokenize` with line
breaks treated as blanks: a `%` comment ends at the line break, and a line
break only separates tokens), so the tokens they give one after another are
the elements of `tokenize s`. Both return a byte position, so reading a token
allocates nothing but the token. -/

/-- `tokenStart` from byte `k`, inside a `%` comment if `inComment` (a comment
ends after the next line break). A tail-recursive loop: it allocates nothing. -/
def tokenStartFrom (s : String) (n k : Nat) (inComment : Bool) : Nat :=
  if h : k < n then
    let c := byteAt s k
    if inComment then tokenStartFrom s n (k + 1) (c != 10)
    else if isBlankByte c || c == 10 then tokenStartFrom s n (k + 1) false
    -- `%` comment up to the end of the line
    else if c == 37 then tokenStartFrom s n (k + 1) true
    else k
  else n
termination_by n - k

/-- The first byte at or after `i` where a token of `s` starts
(`n = s.utf8ByteSize`), or `n` if no token follows. -/
@[inline] def tokenStart (s : String) (n i : Nat) : Nat := tokenStartFrom s n i false

/-- The end of the token of `s` that starts at byte `a < n`: `a + 1` for `;`,
else the first separator after `a` (or `n`). -/
def tokenStop (s : String) (n a : Nat) : Nat := Id.run do
  if byteAt s a == 59 then return a + 1
  let mut k := a + 1
  while k < n && !isSepByte (byteAt s k) do k := k + 1
  return k

/-- The token at the byte range `[a, b)` of `s`, as `tokenize` builds it (the
literal `";"` for a semicolon). -/
@[inline] def tokenAt (s : String) (a b : Nat) : String :=
  if b == a + 1 && byteAt s a == 59 then ";" else String.Pos.Raw.extract s ⟨a⟩ ⟨b⟩

/-- The first token at or after byte `i` (`none` at the end of the input) and
the byte position after it. -/
def scanToken (s : String) (i : Nat) : Option String × Nat :=
  let n := s.utf8ByteSize
  let a := tokenStart s n i
  if a < n then
    let b := tokenStop s n a
    (some (tokenAt s a b), b)
  else (none, n)

/-- The `k`-th token (`k ≥ 1`) at or after byte `i`; `""` past the end. -/
def tokenAhead (s : String) (i k : Nat) : String := Id.run do
  let n := s.utf8ByteSize
  let mut i := i
  let mut t := ""
  for _ in [0:k] do
    let a := tokenStart s n i
    if a < n then
      let b := tokenStop s n a
      t := tokenAt s a b
      i := b
    else return ""
  return t

/-- `N` if the bytes `[a, b)` of `s` are `x<N>` with `N ≥ 1` written in
decimal without leading zeros, else `0`: `canonXIndexAt? (tokenAt s a b) 0`
is `some (N-1)` exactly when this is `N ≥ 1`, without building the token. -/
def xNumIn (s : String) (a b : Nat) : Nat :=
  -- 120 = 'x', 49..57 = '1'..'9'
  if a + 2 > b || byteAt s a != 120 then 0
  else
    let c := byteAt s (a + 1)
    if c < 49 || c > 57 then 0 else go (a + 1) 0
where
  /-- The decimal value `v` of the digits read so far extended by the bytes
  `[i, b)`, or `0` if one of them is not a digit `0`..`9` (48..57). -/
  go (i v : Nat) : Nat :=
    if h : i < b then
      let c := byteAt s i
      if c < 48 || c > 57 then 0 else go (i + 1) (v * 10 + (c - 48).toNat)
    else v
  termination_by b - i

/-- `N` if the token `[a, b)` of `s` is `x<N>` or `~x<N>` (the `x<N>` index
`N - 1` that `parseVeriPBProofWith` reads in every token), else `0`. -/
@[inline] def tokenXNum (s : String) (a b : Nat) : Nat :=
  -- 126 = '~', 120 = 'x'
  let off := if byteAt s a == 126 then 1 else 0
  if a + off < b && byteAt s (a + off) == 120 then xNumIn s (a + off) b else 0

/-- The number of tokens of `s` (`(tokenize s).size`) and the largest `x<N>`
index `N - 1` of a token (`tokenXNum`; `none` if no token has one), without
building the tokens. -/
def proofTokenStats (s : String) : Nat × Option Nat := Id.run do
  let n := s.utf8ByteSize
  let mut count := 0
  let mut maxN := 0
  let mut i := tokenStart s n 0
  while i < n do
    let b := tokenStop s n i
    count := count + 1
    let v := tokenXNum s i b
    if v > maxN then maxN := v
    i := tokenStart s n b
  return (count, if maxN == 0 then none else some (maxN - 1))

/-- The first token of `s` with an `x<N>` index `N - 1` of at least `bound`
(`""` if there is none). -/
def firstXTokenAbove (s : String) (bound : Nat) : String := Id.run do
  let n := s.utf8ByteSize
  let mut i := tokenStart s n 0
  while i < n do
    let b := tokenStop s n i
    let v := tokenXNum s i b
    if v != 0 && v - 1 ≥ bound then return tokenAt s i b
    i := tokenStart s n b
  return ""

-- Token-based parser infrastructure

/-- Parser state: the input read one token at a time, the number of tokens
consumed (`pos`), the variable table, and whether an unknown variable name
may be given a fresh index (`allowFresh`). `cur` is the current token and
`bytePos` the byte position after it; at the end of the input `cur` is `""`
(a token is never empty). With `fromArray` (the reference parser
`parseVeriPBProofWithRef`, tests only) the tokens are read from `tokens` at
index `pos` instead. -/
structure ParseState where
  input : String
  bytePos : Nat
  cur : String
  tokens : Array String := #[]
  fromArray : Bool := false
  pos : Nat
  vars : VarTable := {}
  allowFresh : Bool := false
  /-- Every variable index must be below this bound (see `parseInit`). -/
  varBound : Nat

/-- Parser monad: Except for errors, State for position. -/
abbrev ParseM := EStateM String ParseState

/-- Peek at the current token without consuming it. -/
def peek : ParseM String := do
  let s ← get
  if s.fromArray then
    if h : s.pos < s.tokens.size then
      return s.tokens[s.pos]
    else
      throw "unexpected end of input"
  else if s.cur.isEmpty then
    throw "unexpected end of input"
  else
    return s.cur

/-- Peek `k` tokens ahead (`peekAt 0 = peek`); `""` past the end. -/
def peekAt (k : Nat) : ParseM String := do
  let s ← get
  if s.fromArray then
    return s.tokens.getD (s.pos + k) ""
  else if k == 0 || s.cur.isEmpty then
    return s.cur
  else
    return tokenAhead s.input s.bytePos k

/-- Consume and return the current token. -/
def next : ParseM String := do
  let s ← get
  if s.fromArray then
    if h : s.pos < s.tokens.size then
      let tok := s.tokens[s.pos]
      set { s with pos := s.pos + 1 }
      return tok
    else
      throw "unexpected end of input"
  else if s.cur.isEmpty then
    throw "unexpected end of input"
  else
    let tok := s.cur
    let n := s.input.utf8ByteSize
    let a := tokenStart s.input n s.bytePos
    if a < n then
      let b := tokenStop s.input n a
      set { s with cur := tokenAt s.input a b, bytePos := b, pos := s.pos + 1 }
    else
      set { s with cur := "", bytePos := n, pos := s.pos + 1 }
    return tok

/-- Expect a specific token. -/
def expect (tok : String) : ParseM Unit := do
  let t ← next
  if t != tok then
    throw s!"expected '{tok}', got '{t}'"

/-- Expect and consume a semicolon. -/
def expectSemicolon : ParseM Unit := expect ";"

/-- Consume the current token if it equals `tok`. -/
def accept (tok : String) : ParseM Bool := do
  if (← peekAt 0) == tok then
    let _ ← next
    return true
  else return false

/-- Try to parse a natural number from the current token. -/
def parseNat : ParseM Nat := do
  let tok ← next
  match natTokenVal? tok with
  | some n => return n
  | none => throw s!"expected natural number, got '{tok}'"

/-- Parse a signed integer token (`5`, `+5`, `-5`). -/
def parseInt : ParseM Int := do
  let tok ← next
  match intTokenVal? tok with
  | some n => return n
  | none => throw s!"expected integer, got '{tok}'"

/-- Resolve a variable name to its index (see the module doc), given
`cx = canonXIndex? name`. -/
def resolveVarIdx (name : String) (cx : Option Nat) : ParseM Nat := do
  let s ← get
  match cx with
  | some i =>
    if !s.vars.owned.isEmpty && s.vars.owned.contains i then
      throw s!"variable '{name}' collides with a named variable of the same index"
    if i ≥ s.varBound then
      throw s!"variable index of '{name}' too large"
    if i + 1 > s.vars.numVars then
      set { s with vars := { s.vars with numVars := i + 1 } }
    return i
  | none =>
    if !isVarName name then
      throw s!"invalid variable name '{name}'"
    match s.vars.names[name]? with
    | some i => return i
    | none =>
      if !s.allowFresh then
        throw s!"unknown variable '{name}'"
      let i := s.vars.numVars
      -- unreachable for parser states built by `parseInit`: fresh indices
      -- start at `maxX`, and each fresh name is a token
      if i ≥ s.varBound then
        throw s!"too many variables (fresh name '{name}')"
      set { s with vars := { names := s.vars.names.insert name i,
                             owned := s.vars.owned.insert i,
                             numVars := i + 1 } }
      return i

/-- Resolve a variable name to its index (see the module doc). -/
@[inline] def resolveVar (name : String) : ParseM Nat :=
  resolveVarIdx name (canonXIndex? name)

/-- Run `x` with fresh variable names allowed. -/
def withFresh {α : Type} (x : ParseM α) : ParseM α := do
  let old := (← get).allowFresh
  modify fun s => { s with allowFresh := true }
  let r ← x
  modify fun s => { s with allowFresh := old }
  return r

-- Parsed CNF types

/-- A DIMACS clause: list of signed integers (positive = pos literal, negative = neg). -/
abbrev DimacsClause := List Int

/-- Parsed DIMACS CNF formula. -/
structure DimacsFormula where
  numVars : Nat
  numClauses : Nat
  clauses : Array DimacsClause
  deriving Repr

-- DIMACS CNF parser

/-- Parse a DIMACS literal (nonzero integer) into Sat.PB.Literal.
    DIMACS variable i (1-indexed) maps to PB variable (i-1) (0-indexed). -/
def dimacsLitToPB (lit : Int) : Except String Sat.PB.Literal :=
  if lit > 0 then
    .ok (.pos (lit.toNat - 1))
  else if lit < 0 then
    .ok (.neg ((-lit).toNat - 1))
  else
    .error "DIMACS literal 0 is not a valid literal"

/-- Convert a DIMACS clause to a PB constraint.
    Clause `[l1, l2, ..., lk]` becomes `1·l1 + 1·l2 + ... + 1·lk >= 1`. -/
def dimacsClauseToPB (clause : DimacsClause) : Except String Sat.PB.Constr := do
  let terms ← clause.mapM fun lit => do
    let pbLit ← dimacsLitToPB lit
    return (1, pbLit)
  return ⟨terms, 1⟩

/-- Parse DIMACS CNF format from a token stream.
    Expected: `p cnf <numVars> <numClauses>` then clauses terminated by `0`.
    Validates clause count and literal bounds. -/
def parseDimacs (input : String) : Except String DimacsFormula := do
  let tokens := tokenize input (dimacsComments := true)
  -- Find "p" "cnf" header
  let rec findP (pos : Nat) : Nat :=
    if h : pos < tokens.size && tokens[pos]! != "p" then findP (pos + 1) else pos
  termination_by tokens.size - pos
  decreasing_by simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega
  let pos := findP 0
  if pos + 3 >= tokens.size then
    throw "missing 'p cnf' header"
  if tokens[pos]! != "p" || tokens[pos + 1]! != "cnf" then
    throw "expected 'p cnf' header"
  let numVarsStr := tokens[pos + 2]!
  let numClausesStr := tokens[pos + 3]!
  let numVars ← match numVarsStr.toNat? with
    | some n => pure n
    | none => throw s!"invalid numVars: {numVarsStr}"
  let numClauses ← match numClausesStr.toNat? with
    | some n => pure n
    | none => throw s!"invalid numClauses: {numClausesStr}"
  -- Parse clauses: sequences of integers terminated by 0; any other token is an error
  let rec parseClauses (pos : Nat) (clauses : Array DimacsClause) (current : DimacsClause) :
      Except String (Array DimacsClause × DimacsClause) :=
    if pos < tokens.size then
      let tok := tokens[pos]!
      match tok.toInt? with
      | some 0 => parseClauses (pos + 1) (clauses.push current.reverse) []
      | some n => parseClauses (pos + 1) clauses (n :: current)
      | none => .error s!"DIMACS: invalid literal '{tok}' (expected an integer)"
    else .ok (clauses, current)
  termination_by tokens.size - pos
  let (clauses, remaining) ← parseClauses (pos + 4) #[] []
  if !remaining.isEmpty then
    throw "DIMACS: unterminated clause (missing trailing 0)"
  -- Validate clause count
  if clauses.size != numClauses then
    throw s!"DIMACS clause count mismatch: header declares {numClauses}, found {clauses.size}"
  -- Validate literal bounds
  for clause in clauses do
    for lit in clause do
      let absLit := if lit ≥ 0 then lit.toNat else (-lit).toNat
      -- Note: absLit == 0 check removed (unreachable: parser uses 0 as terminator)
      if absLit > numVars then
        throw s!"DIMACS literal {lit} out of bounds (numVars={numVars})"
  return ⟨numVars, numClauses, clauses⟩


-- Parsed VeriPB proof types

/-- A literal in OPB format: variable name with optional negation. After
parsing, the name is always the canonical `x<idx+1>`. -/
inductive OPBLit where
  | pos : String → OPBLit   -- `x3` → positive literal for variable "x3"
  | neg : String → OPBLit   -- `~x3` → negative literal for variable "x3"
  deriving Repr, BEq

/-- A term in OPB format: coefficient and literal. -/
structure OPBTerm where
  coeff : Nat
  lit : OPBLit
  deriving Repr

/-- An OPB constraint `Σ coeff·lit ≥ degree`: terms and degree. Negative
coefficients and a negative degree are normalized away at parse time. -/
structure OPBConstr where
  terms : List OPBTerm
  degree : Nat
  deriving Repr

/-- An operation in a `pol` RPN sequence. -/
inductive PolOp where
  | pushId (id : Nat)          -- Push constraint by ID
  | pushNat (n : Nat)          -- Push raw integer (for `*` / `d` / `-` operands)
  | pushLitAxiom (l : OPBLit) -- Push literal axiom (l >= 0)
  | add                        -- Pop two, add
  | mul                        -- Pop nat and constraint, multiply
  | div                        -- Pop nat and constraint, divide (ceiling)
  | saturate                   -- Pop one, saturate
  | weaken (varName : String)  -- Pop one, weaken by removing variable
  | lowerRhs                   -- `k -`: pop nat k and constraint, degree - k
  | divVar                     -- `k c`: pop nat k and constraint, variable-form division
  | mir                        -- `k n`: pop nat k and constraint, normalized MIR cut
  | mirVar                     -- `k m`: pop nat k and constraint, variable-form MIR cut
  deriving Repr

/-- A RUP hint: either a constraint ID or `~` (the negated constraint). -/
inductive RupHint where
  | id (n : Nat)   -- Constraint ID
  | negC           -- The `~` symbol: negated target constraint
  deriving Repr, Inhabited

/-- An objective as written in a proof (`eobj`, `obju`): integer
coefficients over literals plus a constant, `Σ coeff·lit + constant`. -/
structure ProofObjective where
  terms : List (Int × OPBLit)
  constant : Int
  deriving Repr

/-- A bound in `conclusion BOUNDS`: an integer or `INF`. -/
inductive Bound where
  | finite (v : Int)
  | inf
  deriving Repr, BEq

/-- `scope leq` / `scope geq` inside a `dom`/`red` subproof. -/
inductive ScopeKind where
  | leq
  | geq
  deriving Repr, BEq

/-- `obju new` / `obju diff`. -/
inductive ObjUpdateKind where
  | new
  | diff
  deriving Repr, BEq

/-- Which strengthening rule a `strengthening` step came from. -/
inductive StrengtheningRule where
  | red
  | dom
  deriving Repr, BEq

/-- Output guarantee other than `NONE` (`output NONE ;` is `ProofStep.output`). -/
inductive OutputGuarantee where
  | derivable
  | equisatisfiable
  | equioptimal
  deriving Repr, BEq

/-- Output type of an `output` statement. -/
inductive OutputKind where
  | file                                     -- `FILE`: formula in a separate file
  | implicit                                 -- `IMPLICIT`
  | permutation (ids : List Nat)             -- `PERMUTATION ids`
  | constraints (objective : Option ProofObjective) (isMax : Bool)
      (constrs : List OPBConstr)             -- `CONSTRAINTS opb ... end`
  deriving Repr

/-- Transitivity block of a `def_order`. -/
structure OrderTransitivity (σ : Type) where
  freshRight : List Nat
  freshAux1 : List Nat
  freshAux2 : List Nat
  /-- Items of `proof ... qed` (usually `proofgoal` steps). -/
  proof : Array σ
  deriving Repr

/-- A `def_order` block. Variables are global variable indices. -/
structure OrderDef (σ : Type) where
  name : String
  left : List Nat
  right : List Nat
  aux : List Nat
  /-- Items of the `spec ... end` block, if present. -/
  spec : Option (Array σ)
  /-- Constraints of the `def ... end` block. -/
  defConstrs : List OPBConstr
  transitivity : Option (OrderTransitivity σ)
  /-- Items of the reflexivity `proof ... qed` block, if present. -/
  reflexivity : Option (Array σ)
  deriving Repr

/-- A proof step in the VeriPB kernel format (the output of
`veripb --elaborate`, VeriPB 3.0.1).

A subproof (of `red`/`dom`, checked `delc`, `obju`) is stored as its item
array plus the optional `qed : id` hint. Items are steps, `proofgoal` steps
and `scope` steps; the last two occur only inside subproofs. -/
inductive ProofStep where
  | formulaSize (n : Nat)                          -- `f N ;`
  | pol (ops : List PolOp)                         -- `pol <RPN> ;`
  | rup (constr : OPBConstr) (hints : List RupHint) -- `rup C : hints ;`
  | ia (constr : OPBConstr) (premise : Option Nat) -- `ia C : id ;`
  | deld (ids : List Nat)                          -- `deld ids ;`
  | delc (ids : List Nat)                          -- `delc ids ;` (unchecked)
  /-- Checked deletion `delc ids : ω [: subproof ... qed [: id]] ;`. -/
  | delcChecked (ids : List Nat) (subst : List (String × String))
      (subproof : Option (Array ProofStep × Option Nat))
  | core (ids : List Nat)                          -- `core id ids ;`
  | coreRange (lo hi : Nat)                        -- `core range lo hi ;` ([lo, hi))
  | strengtheningToCore (on : Bool)                -- `strengthening_to_core on|off ;`
  | pbc (constr : OPBConstr) (steps : Array ProofStep) (resultId : Nat)
  /-- `red C : ω [: subproof ... qed ;]` whose subproof consists of
      `proofgoal` blocks with hints only (or is absent).
      goals: (goalId, inner steps, result constraint id) -/
  | red (constr : OPBConstr) (subst : List (String × String))
        (goals : Array (String × Array ProofStep × Nat))
  /-- `dom C : ω [: subproof ... qed ;]`, same shape restriction as `red`. -/
  | dom (constr : OPBConstr) (subst : List (String × String))
        (goals : Array (String × Array ProofStep × Nat))
  /-- `red`/`dom` with a general subproof: top-level steps, `scope` blocks,
      proofgoals without hint, or a `qed : id` hint. -/
  | strengthening (rule : StrengtheningRule) (constr : OPBConstr)
      (subst : List (String × String)) (items : Array ProofStep)
      (qedHint : Option Nat)
  /-- `proofgoal ID ... qed [: id] ;` (only inside subproofs). -/
  | proofgoal (goalId : String) (steps : Array ProofStep) (hint : Option Nat)
  /-- `scope leq|geq ... end ;` (only inside subproofs). -/
  | scope (kind : ScopeKind) (items : Array ProofStep)
  | defOrder (order : OrderDef ProofStep)          -- `def_order ... end ;`
  | loadOrder (name : Option String) (lits : List OPBLit) -- `load_order [name lits] ;`
  | sol (lits : List OPBLit) (value : Option Int)  -- `sol lits [: v] ;`
  | soli (lits : List OPBLit) (value : Option Int) -- `soli lits [: v] ;`
  | obji (value : Int)                             -- `obji v ;`
  | eobj (obj : ProofObjective)                    -- `eobj f ;`
  /-- `obju new|diff f [: subproof ... qed [: id]] ;` -/
  | obju (kind : ObjUpdateKind) (obj : ProofObjective)
      (subproof : Option (Array ProofStep × Option Nat))
  | output                                         -- `output NONE ;`
  | outputClaim (guarantee : OutputGuarantee) (kind : OutputKind)
  | conclusion (id : Nat)                          -- `conclusion UNSAT : id ;`
  | conclusionSat (lits : Option (List OPBLit))    -- `conclusion SAT [: lits] ;`
  /-- `conclusion BOUNDS lb [: id] ub [: lits] ;` -/
  | conclusionBounds (lb : Bound) (lbHint : Option Nat) (ub : Bound)
      (ubLits : Option (List OPBLit))
  | conclusionNone                                 -- `conclusion NONE ;`
  deriving Repr

/-- A complete parsed VeriPB kernel proof. `numVars` is the variable count
after the proof's fresh variables were added, `names` the full name table
(non-`x<N>` names with their indices). -/
structure VeriPBProof where
  steps : Array ProofStep
  numVars : Nat := 0
  names : List (String × Nat) := []
  deriving Repr

-- OPB constraint parser

/-- Parse a variable name from a token. Returns the variable name (without ~).
    Tokens like "x3" → pos "x3", "~x3" → neg "x3". -/
def parseOPBLit (tok : String) : Except String OPBLit :=
  if tok.startsWith "~" then
    let varName := (tok.drop 1).toString
    if varName.isEmpty then
      throw "empty variable name after ~"
    else
      .ok (.neg varName)
  else
    if tok.isEmpty then
      throw "empty variable name"
    else
      .ok (.pos tok)

/-- Convert a variable name like "x3" to a 0-based variable index. -/
def varNameToIdx (varName : String) : Except String Nat :=
  if varName.startsWith "x" then
    match (varName.drop 1).toString.toNat? with
    | some n => if n > 0 then .ok (n - 1)
                else .error "variable index must be > 0"
    | none => .error s!"invalid variable name: {varName}"
  else .error s!"expected variable name starting with 'x', got: {varName}"

/-- Convert raw substitution string pairs to kernel-level (Nat x SubstVal),
in the order of first occurrence. `seen` maps each variable of `acc` (the
result so far, reversed) to its value. -/
def parseSubstPairs (pairs : List (String × String)) (numVars : Nat) :
    Except String (List (Nat × Sat.PB.SubstVal)) :=
  let rec go (remaining : List (String × String))
      (seen : Std.HashMap Nat Sat.PB.SubstVal) (acc : List (Nat × Sat.PB.SubstVal)) :
      Except String (List (Nat × Sat.PB.SubstVal)) :=
    match remaining with
    | [] => .ok acc.reverse
    | (varStr, valStr) :: rest => do
      let varIdx ← varNameToIdx varStr
      if varIdx >= numVars then
        .error s!"substitution variable {varStr} (index {varIdx}) out of range \
          (numVars={numVars})"
      else
        let sv : Sat.PB.SubstVal ←
          if valStr == "0" then .ok .zero
          else if valStr == "1" then .ok .one
          else match parseOPBLit valStr with
          | .ok (.pos vn) => do
            let j ← varNameToIdx vn
            if j >= numVars then
              .error s!"substitution target {vn} (index {j}) out of range \
                (numVars={numVars})"
            else .ok (.posLit j)
          | .ok (.neg vn) => do
            let j ← varNameToIdx vn
            if j >= numVars then
              .error s!"substitution target ~{vn} (index {j}) out of range \
                (numVars={numVars})"
            else .ok (.negLit j)
          | .error e => .error s!"invalid substitution value '{valStr}': {e}"
        -- a repeated entry with the same target is ignored, a conflicting one is
        -- an error (VeriPB and CakePB use the last entry)
        match seen[varIdx]? with
        | some sv' =>
          if sv' == sv then go rest seen acc
          else .error s!"conflicting substitutions for variable {varStr} (index {varIdx})"
        | none => go rest (seen.insert varIdx sv) ((varIdx, sv) :: acc)
  go pairs ∅ []

/-- Parse a coefficient string like "+1", "3", "-2" into an Int.
    Supports both positive and negative coefficients. -/
def parseCoeffInt (tok : String) : Except String Int :=
  match intTokenVal? tok with
  | some n => .ok n
  | none => .error s!"invalid coefficient: {tok}"

/-- Negate an OPB literal. -/
def OPBLit.negate : OPBLit → OPBLit
  | .pos name => .neg name
  | .neg name => .pos name


/-! ### Proof parser

The grammar follows VeriPB 3.0.1 (`src/parser/parser.rs`, rule dispatch in
`Parser::rule`) restricted to the statements that `veripb --elaborate`
writes (`elaborate()` in `src/rules/*.rs`). -/

/-- If the token is a literal (`name` or `~name`) by its spelling, resolve
the variable with `resolveVarIdx` and return the literal in canonical form;
otherwise `none`. -/
def parseLitTok? (tok : String) : ParseM (Option OPBLit) := do
  -- 126 = '~'
  let neg := byteAt tok 0 == 126
  let cx := canonXIndexAt? tok (if neg then 1 else 0)
  let name := if neg then (tok.drop 1).toString else tok
  if cx.isNone && !isVarName name then return none
  let i ← resolveVarIdx name cx
  -- an `x<N>` name is already canonical; reuse the string
  let canon := if cx.isSome then name else canonVarName i
  return some (if neg then .neg canon else .pos canon)

/-- Parse a literal token `name` or `~name`; the variable is resolved with
`resolveVar` and written in canonical form. -/
def parseLitTok (tok : String) : ParseM OPBLit := do
  match ← parseLitTok? tok with
  | some l => return l
  | none => throw s!"expected a literal, got '{tok}'"

/-- `Σ cᵢ·lᵢ ≥ d` with integer coefficients and degree, normalized to
nonnegative coefficients (`-a·l ≡ a·~l - a`) and a degree clamped at `0`
(a constraint `Σ ≥ d` with `d ≤ 0` over a nonnegative sum is trivially
true, as is `Σ ≥ 0`). -/
def mkGeqConstr (terms : List (Int × OPBLit)) (degree : Int) : OPBConstr :=
  let (ts, adj) := terms.foldl (init := (([] : List OPBTerm), (0 : Int)))
    fun (acc, adj) (c, l) =>
      if c ≥ 0 then (⟨c.toNat, l⟩ :: acc, adj)
      else (⟨(-c).toNat, l.negate⟩ :: acc, adj - c)
  ⟨ts.reverse, (degree + adj).toNat⟩

/-- Parse `c₁ l₁ c₂ l₂ ...` up to (not including) a token in `stops`. -/
def parseIntTerms (stops : List String) : ParseM (List (Int × OPBLit)) := do
  let mut terms : List (Int × OPBLit) := []
  while !stops.contains (← peek) do
    let c ← parseInt
    let lit ← parseLitTok (← next)
    terms := (c, lit) :: terms
  return terms.reverse

/-- Parse a proof constraint `c₁ l₁ ... ≥ d` (the form VeriPB's elaborator
writes; `d` may be negative). Also handles the empty left-hand side. -/
def parseOPBConstr : ParseM OPBConstr := do
  let terms ← parseIntTerms [">="]
  expect ">="
  let degree ← parseInt
  return mkGeqConstr terms degree

/-- Parse an OPB constraint with relation `>=`, `<=` or `=` and the final
`;` (used in `def` blocks and `CONSTRAINTS` listings). Returns the `≥`
part first, then the `≤` part, as VeriPB's `generate_constraints` does. -/
def parseRelConstr : ParseM (List OPBConstr) := do
  if (← peek).startsWith "@" then let _ ← next  -- optional label
  let terms ← parseIntTerms [">=", "<=", "="]
  let rel ← next
  let degree ← parseInt
  expectSemicolon
  let geq := mkGeqConstr terms degree
  let leq := mkGeqConstr (terms.map fun (c, l) => (-c, l)) (-degree)
  match rel with
  | ">=" => return [geq]
  | "<=" => return [leq]
  | _ => return [geq, leq]

/-- Parse the RPN operations for a `pol` step (VeriPB `pol_rule`).
Tokens are consumed until `;`. A number directly before `*`, `d` or `-` is
an integer operand, every other number a constraint ID; `w` consumes the
variable that precedes it (`x3 w`). `c` is division in variable form, `n`
and `m` are the normalized and variable-form mixed-integer rounding cuts;
a number directly before them is their integer operand. -/
def parsePolOps : ParseM (List PolOp) := do
  let mut ops : List PolOp := []
  while (← peek) != ";" do
    let tok ← next
    if tok == "+" then
      ops := .add :: ops
    else if tok == "-" then
      ops := .lowerRhs :: ops
    else if tok == "s" then
      ops := .saturate :: ops
    else if tok == "*" then
      ops := .mul :: ops
    else if tok == "d" then
      ops := .div :: ops
    else if tok == "c" then
      ops := .divVar :: ops
    else if tok == "n" then
      ops := .mir :: ops
    else if tok == "m" then
      ops := .mirVar :: ops
    else if tok == "w" then
      match ops with
      | .pushLitAxiom (.pos varName) :: rest => ops := .weaken varName :: rest
      | _ => throw "weakening: expected a variable before 'w'"
    else
      match ← parseLitTok? tok with
      | some lit => ops := .pushLitAxiom lit :: ops
      | none =>
        match natTokenVal? tok with
        | some n =>
          let nextTok ← peek
          if nextTok == "*" || nextTok == "d" || nextTok == "-" ||
              nextTok == "c" || nextTok == "n" || nextTok == "m" then
            ops := .pushNat n :: ops
          else
            ops := .pushId n :: ops
        | none => throw s!"unexpected token in pol: '{tok}'"
  return ops.reverse

/-- Parse RUP hints: list of constraint IDs and/or `~`, terminated by `;`. -/
def parseRupHints : ParseM (List RupHint) := do
  let mut hints : List RupHint := []
  while (← peek) != ";" do
    let tok ← next
    if tok == "~" then
      hints := .negC :: hints
    else
      match natTokenVal? tok with
      | some n => hints := .id n :: hints
      | none => throw s!"unexpected RUP hint: '{tok}'"
  return hints.reverse

/-- Parse a list of constraint IDs up to `;` or `:` (not consumed). -/
def parseIdList : ParseM (List Nat) := do
  let mut ids : List Nat := []
  while (← peek) != ";" && (← peek) != ":" do
    let n ← parseNat
    ids := n :: ids
  return ids.reverse

/-- Parse solution literals up to `;` or `:` (not consumed). -/
def parseSolLits : ParseM (List OPBLit) := do
  let mut lits : List OPBLit := []
  while (← peek) != ";" && (← peek) != ":" do
    lits := (← parseLitTok (← next)) :: lits
  return lits.reverse

/-- Parse a witness `v₁ -> a₁ v₂ -> a₂ ...` (VeriPB `witness`; the arrow
may be omitted) up to and including the closing `:` or `;`, which is
returned. Values are `0`, `1` or a literal. -/
def parseWitness : ParseM (List (String × String) × String) := do
  let mut pairs : List (String × String) := []
  let mut tok ← next
  while tok != ":" && tok != ";" do
    if tok.startsWith "~" then
      throw s!"witness: expected a variable, got '{tok}'"
    let i ← resolveVar tok
    let _ ← accept "->"
    let valTok ← next
    let val ← if valTok == "0" || valTok == "1" then pure valTok
      else match ← parseLitTok valTok with
        | .pos n => pure n
        | .neg n => pure ("~" ++ n)
    pairs := (canonVarName i, val) :: pairs
    tok ← next
  return (pairs.reverse, tok)

/-- Parse an objective `c₁ l₁ ... [k]` (VeriPB `objective`) up to `;` or
`:` (not consumed): coefficient-literal pairs and an optional trailing
constant. -/
def parseObjective : ParseM ProofObjective := do
  let mut terms : List (Int × OPBLit) := []
  let mut constant : Int := 0
  let mut nonempty := false
  while (← peek) != ";" && (← peek) != ":" do
    let c ← parseInt
    nonempty := true
    let t ← peek
    if t == ";" || t == ":" then
      constant := c
    else
      terms := (c, ← parseLitTok (← next)) :: terms
  if !nonempty then throw "objective: expected a coefficient"
  return ⟨terms.reverse, constant⟩

/-- Parse a bound: a signed integer or `INF`. -/
def parseBound : ParseM Bound := do
  if (← peek) == "INF" then
    let _ ← next
    return .inf
  return .finite (← parseInt)

/-- After `qed` (and an optional repeated keyword): `;` or `: id ;`. -/
def parseQedHint : ParseM (Option Nat) := do
  if ← accept ";" then return none
  expect ":"
  let id ← parseNat
  expectSemicolon
  return some id

/-- Declared variables up to and including `;` (order `vars` blocks). A new
name gets a fresh index. -/
def parseVarDecls : ParseM (List Nat) := withFresh do
  let mut vs : List Nat := []
  while (← peek) != ";" do
    vs := (← resolveVar (← next)) :: vs
  expectSemicolon
  return vs.reverse

/-- Where a statement occurs (VeriPB `Scope`); decides whether `proofgoal`
and `scope` are allowed. -/
inductive StepCtx where
  | top | subproof | scope | proofgoal | proof | spec
  deriving BEq, Inhabited

/-- A `red` step (either constructor): the only statement allowed in the
`spec` block of a `def_order`. -/
def isSpecRedStep : ProofStep → Bool
  | .red .. | .strengthening .red .. => true
  | _ => false

/-- `red`/`dom` with an optional subproof. A subproof that consists of
`proofgoal` blocks with hints and ends with a plain `qed ;` gives the
`red`/`dom` constructor, every other subproof `strengthening`. -/
def mkStrengthening (rule : StrengtheningRule) (constr : OPBConstr)
    (subst : List (String × String))
    (sub : Option (Array ProofStep × Option Nat)) : ProofStep :=
  let simple (goals : Array (String × Array ProofStep × Nat)) : ProofStep :=
    match rule with
    | .red => .red constr subst goals
    | .dom => .dom constr subst goals
  match sub with
  | none => simple #[]
  | some (items, none) =>
    match items.mapM (fun s => match s with
        | .proofgoal gid steps (some h) => some (gid, steps, h)
        | _ => none) with
    | some goals => simple goals
    | none => .strengthening rule constr subst items none
  | some (items, hint) => .strengthening rule constr subst items hint

mutual

/-- Parse statements until the token `stop` (not consumed). -/
partial def parseItems (ctx : StepCtx) (stop : String) :
    ParseM (Array ProofStep) := do
  let mut items : Array ProofStep := #[]
  while (← peek) != stop do
    items := items.push (← parseStep ctx)
  return items

/-- After the `subproof` keyword: items up to `qed`, then `qed [rule]`
followed by `;` or `: id ;` (VeriPB `subproof`, `subproof_qed`). -/
partial def parseSubproof (rule : String) :
    ParseM (Array ProofStep × Option Nat) := do
  let _ ← accept ";"  -- lenient: `subproof ;`
  let items ← parseItems .subproof "qed"
  expect "qed"
  let _ ← accept rule
  let hint ← parseQedHint
  return (items, hint)

/-- `proof ... qed [proof] ;` inside `def_order` (VeriPB `order_proof`). -/
partial def parseOrderProof : ParseM (Array ProofStep) := do
  expect "proof"
  let items ← parseItems .proof "qed"
  expect "qed"
  let _ ← accept "proof"
  expectSemicolon
  return items

/-- Parse the body of `def_order NAME` (VeriPB `def_order_rule`). -/
partial def parseDefOrder (name : String) : ParseM (OrderDef ProofStep) := do
  expect "vars"
  expect "left"
  let left ← parseVarDecls
  expect "right"
  let right ← parseVarDecls
  let aux ← if ← accept "aux" then parseVarDecls else pure []
  expect "end"
  let _ ← accept "vars"
  expectSemicolon
  let spec ← if ← accept "spec" then do
      let items ← parseItems .spec "end"
      -- CakePB `parse_spec_aux`: only `red` steps (VeriPB accepts any rule)
      if !items.all isSpecRedStep then
        throw "def_order: a spec block may contain only red steps"
      expect "end"
      let _ ← accept "spec"
      expectSemicolon
      pure (some items)
    else pure none
  expect "def"
  let mut defRev : List OPBConstr := []  -- in reverse order
  while (← peek) != "end" do
    -- VeriPB `single_constraint`: the `≥` part, or the `≤` part for `<=`;
    -- `=` is rejected (VeriPB `order_def_constraint`, CakePB `parse_def_aux`)
    match ← parseRelConstr with
    | [c] => defRev := c :: defRev
    | _ => throw "def_order: '=' is not allowed in a def block"
  let defConstrs := defRev.reverse
  expect "end"
  let _ ← accept "def"
  expectSemicolon
  let transitivity ← if ← accept "transitivity" then do
      expect "vars"
      expect "fresh_right"
      let freshRight ← parseVarDecls
      let (freshAux1, freshAux2) ← if ← accept "fresh_aux_1" then do
          let a1 ← parseVarDecls
          expect "fresh_aux_2"
          let a2 ← parseVarDecls
          pure (a1, a2)
        else pure ([], [])
      expect "end"
      let _ ← accept "vars"
      expectSemicolon
      let proof ← parseOrderProof
      expect "end"
      let _ ← accept "transitivity"
      expectSemicolon
      pure (some { freshRight, freshAux1, freshAux2, proof : OrderTransitivity ProofStep })
    -- both blocks are mandatory (CakePB `parse_trans_refl_block`; VeriPB
    -- cannot autoprove transitivity and its elaborator always writes both)
    else throw "def_order: missing transitivity block"
  let reflexivity ← if ← accept "reflexivity" then do
      let proof ← parseOrderProof
      expect "end"
      let _ ← accept "reflexivity"
      expectSemicolon
      pure (some proof)
    else throw "def_order: missing reflexivity block"
  expect "end"
  let _ ← accept "def_order"
  expectSemicolon
  return { name, left, right, aux, spec, defConstrs, transitivity, reflexivity }

/-- Parse a single proof step. -/
partial def parseStep (ctx : StepCtx) : ParseM ProofStep := do
  let keyword ← next
  match keyword with
  | "f" =>
    -- read by `parseVeriPBProofWith` directly after the header (CakePB)
    throw "the formula line 'f N ;' is allowed only directly after the header"
  | "pol" =>
    let ops ← parsePolOps
    expectSemicolon
    return .pol ops
  | "rup" =>
    let constr ← parseOPBConstr
    if ← accept ";" then return .rup constr []
    expect ":"
    let hints ← parseRupHints
    expectSemicolon
    return .rup constr hints
  | "ia" =>
    let constr ← parseOPBConstr
    if ← accept ";" then return .ia constr none
    expect ":"
    let id ← parseNat
    expectSemicolon
    return .ia constr (some id)
  | "deld" =>
    let ids ← parseIdList
    expectSemicolon
    return .deld ids
  | "delc" =>
    let ids ← parseIdList
    if ← accept ";" then return .delc ids
    expect ":"
    let (subst, endTok) ← withFresh parseWitness
    if endTok == ";" then return .delcChecked ids subst none
    expect "subproof"
    let sp ← parseSubproof "delc"
    return .delcChecked ids subst (some sp)
  | "core" =>
    match ← next with
    | "id" =>
      let ids ← parseIdList
      expectSemicolon
      return .core ids
    | "range" =>
      let lo ← parseNat
      let hi ← parseNat
      expectSemicolon
      return .coreRange lo hi
    | t => throw s!"core: expected 'id' or 'range', got '{t}'"
  | "strengthening_to_core" =>
    let on ← match ← next with
      | "on" => pure true
      | "off" => pure false
      | t => throw s!"strengthening_to_core: expected 'on' or 'off', got '{t}'"
    expectSemicolon
    return .strengtheningToCore on
  | "output" =>
    let g ← next
    if g == "NONE" then
      expectSemicolon
      return .output
    let guarantee ← match g with
      | "DERIVABLE" => pure OutputGuarantee.derivable
      | "EQUISATISFIABLE" => pure .equisatisfiable
      | "EQUIOPTIMAL" => pure .equioptimal
      | _ => throw s!"unknown output guarantee: {g}"
    match ← next with
    | "FILE" =>
      expectSemicolon
      return .outputClaim guarantee .file
    | "IMPLICIT" =>
      expectSemicolon
      return .outputClaim guarantee .implicit
    | "PERMUTATION" =>
      let ids ← parseIdList
      expectSemicolon
      return .outputClaim guarantee (.permutation ids)
    | "CONSTRAINTS" =>
      expect "opb"
      let mut objective : Option ProofObjective := none
      let mut isMax := false
      let t ← peek
      if t == "min:" || t == "max:" || t == "min" || t == "max" then
        let _ ← next
        isMax := t.startsWith "max"
        if t == "min" || t == "max" then expect ":"
        objective := some (← parseObjective)
        expectSemicolon
      let mut constrs : Array OPBConstr := #[]
      while (← peek) != "end" do
        constrs := constrs.appendList (← parseRelConstr)
      expect "end"
      let _ ← accept "opb"
      expectSemicolon
      return .outputClaim guarantee (.constraints objective isMax constrs.toList)
    | t => throw s!"unknown output type: {t}"
  | "conclusion" =>
    let kind ← next
    match kind with
    | "UNSAT" =>
      expect ":"
      let id ← parseNat
      expectSemicolon
      return .conclusion id
    | "SAT" =>
      if ← accept ";" then return .conclusionSat none
      expect ":"
      let lits ← parseSolLits
      expectSemicolon
      -- `conclusion SAT : ;` is the all-false assignment, as in CakePB
      -- (`parse_assg [] = SOME []`); VeriPB reads it as no hint
      return .conclusionSat (some lits)
    | "BOUNDS" =>
      let lb ← parseBound
      let lbHint ← if ← accept ":" then some <$> parseNat else pure none
      let ub ← parseBound
      -- `ub : ;` is the all-false assignment, as in CakePB
      -- (`parse_assg [] = SOME []`); VeriPB reads it as no hint
      let ubLits ← if ← accept ":" then some <$> parseSolLits else pure none
      expectSemicolon
      return .conclusionBounds lb lbHint ub ubLits
    | "NONE" =>
      expectSemicolon
      return .conclusionNone
    | _ => throw s!"unknown conclusion type: {kind}"
  | "sol" | "soli" =>
    -- VeriPB adds unknown names of a logged solution as new variables
    -- (`sol_common` → `literals` → `VarNameManager::add_by_name`).
    let lits ← withFresh parseSolLits
    let value ← if ← accept ":" then some <$> parseInt else pure none
    expectSemicolon
    return if keyword == "sol" then .sol lits value else .soli lits value
  | "obji" =>
    let v ← parseInt
    expectSemicolon
    return .obji v
  | "eobj" =>
    let obj ← parseObjective
    expectSemicolon
    return .eobj obj
  | "obju" =>
    let kind ← match ← next with
      | "new" => pure ObjUpdateKind.new
      | "diff" => pure .diff
      | t => throw s!"obju: expected 'new' or 'diff', got '{t}'"
    let obj ← parseObjective
    if ← accept ";" then return .obju kind obj none
    expect ":"
    expect "subproof"
    let sp ← parseSubproof "obju"
    return .obju kind obj (some sp)
  | "pbc" =>
    let constr ← parseOPBConstr
    expect ":"
    expect "subproof"
    let _ ← accept ";"  -- semicolon after 'subproof' is optional
    let innerSteps ← parseItems .subproof "qed"
    expect "qed"
    let _ ← accept "pbc"
    expect ":"
    let resultId ← parseNat
    expectSemicolon
    return .pbc constr innerSteps resultId
  | "red" | "dom" =>
    let rule := if keyword == "red" then StrengtheningRule.red else .dom
    -- A name first seen in the constraint or the witness is a fresh
    -- (extension) variable.
    let constr ← withFresh parseOPBConstr
    if ← accept ";" then return mkStrengthening rule constr [] none
    expect ":"
    let (subst, endTok) ← withFresh parseWitness
    if endTok == ";" then return mkStrengthening rule constr subst none
    let kw ← next
    if kw != "subproof" && kw != "begin" then
      throw s!"expected 'subproof' in {keyword} step, got '{kw}'"
    let sp ← parseSubproof keyword
    return mkStrengthening rule constr subst (some sp)
  | "proofgoal" =>
    if !(ctx == .subproof || ctx == .scope || ctx == .proof) then
      throw "'proofgoal' outside a subproof"
    let goalId ← next
    let isHash := goalId.startsWith "#" && isDecDigits (goalId.drop 1).toString
    if !isHash && !isDecDigits goalId then
      throw s!"invalid proofgoal ID '{goalId}'"
    let steps ← parseItems .proofgoal "qed"
    expect "qed"
    let _ ← accept goalId
    let hint ← parseQedHint
    return .proofgoal goalId steps hint
  | "scope" =>
    if ctx != .subproof then
      throw "'scope' outside a subproof"
    let kind ← match ← next with
      | "leq" => pure ScopeKind.leq
      | "geq" => pure .geq
      | t => throw s!"scope: expected 'leq' or 'geq', got '{t}'"
    let items ← parseItems .scope "end"
    expect "end"
    let _ ← accept "scope"
    expectSemicolon
    return .scope kind items
  | "def_order" =>
    let name ← next
    return .defOrder (← parseDefOrder name)
  | "load_order" =>
    if ← accept ";" then return .loadOrder none []
    let name ← next
    let lits ← parseSolLits
    expectSemicolon
    return .loadOrder (some name) lits
  | other => throw s!"unknown proof step keyword: '{other}'"

end

/-! ### The proof driver

A proof is the header, the top-level steps up to `end`, and the trailer.
`foldTopSteps` reads the top-level steps one at a time with `parseTopStep?`
and folds a function over them; it is total (recursion on `fuel`), so that
`StepRefine` can prove that folding a function over the steps while they are
parsed (the fused fast checker) gives what folding it over the collected
steps gives (`StepRefine.parseProofFold_eq`). `parseStep` stays `partial`
and is only called, never unfolded. Every top-level step consumes at least
one token (`parseStep` starts with `next`), so fuel above the number of
tokens, for instance the byte length plus one, is never used up. -/

/-- The header `pseudo-Boolean proof version 3.0` and the formula line
`f N ;`: `N`. -/
def parseHeader : ParseM Nat := do
  expect "pseudo-Boolean"
  expect "proof"
  expect "version"
  expect "3.0"
  -- the formula line `f N ;` must follow the header and occurs nowhere
  -- else (CakePB; VeriPB 3.0.2 accepts a proof without it and further
  -- `f` lines); it is the first step, `parseStep` rejects `f`
  if (← peek) != "f" then
    throw "expected the formula line 'f N ;' after the header"
  let _ ← next
  let n ← parseNat
  expectSemicolon
  return n

/-- The next top-level step, or `none` at `end`. -/
def parseTopStep? : ParseM (Option ProofStep) := do
  if (← peek) != "end" then
    return some (← parseStep .top)
  else
    return none

/-- Whether the last byte of `s` that is not a blank or a line break is inside a
`%` comment (a `%` before it on its line). -/
def commentAtEnd (s : String) : Bool := Id.run do
  let mut q := s.utf8ByteSize
  while q > 0 && (isBlankByte (byteAt s (q - 1)) || byteAt s (q - 1) == 10) do
    q := q - 1
  -- 10 = line break, 37 = '%'
  while q > 0 && byteAt s (q - 1) != 10 do
    if byteAt s (q - 1) == 37 then return true
    q := q - 1
  return false

/-- The trailer `end pseudo-Boolean proof ;`, after which only blanks and line
breaks may follow (VeriPB 3.0.2 also rejects a `%` comment there): no further
token, and the last text of the input is not in a comment (with no token after
the trailer, its `;` is the last token of the input). -/
def parseTrailer : ParseM Unit := do
  expect "end"
  expect "pseudo-Boolean"
  expect "proof"
  expectSemicolon
  if (← peekAt 0) != "" || commentAtEnd (← get).input then
    throw "text after the end of the proof"

/-- Read the top-level steps up to `end` (not consumed) with `parseTopStep?`
and fold `f` over them from `b`; at most `fuel - 1` steps. -/
def foldTopSteps {β : Type} (f : β → ProofStep → β) : Nat → β → ParseM β
  | 0, _ => fun s => .error "too many top-level steps" s
  | k + 1, b => fun s =>
    match parseTopStep? s with
    | .error e s' => .error e s'
    | .ok none s' => .ok b s'
    | .ok (some st) s' => foldTopSteps f k (f b st) s'

/-- A complete proof, from the header to `end pseudo-Boolean proof ;`, with
`f` folded over its steps from `b`: the formula line `.formulaSize N` first,
then the top-level steps (`foldTopSteps f fuel`). -/
def parseProofFold {β : Type} (fuel : Nat) (f : β → ProofStep → β) (b : β) :
    ParseM β := fun s0 =>
  match parseHeader s0 with
  | .error e s => .error e s
  | .ok n s1 =>
    match foldTopSteps f fuel (f b (.formulaSize n)) s1 with
    | .error e s => .error e s
    | .ok b' s2 =>
      match parseTrailer s2 with
      | .error e s => .error e s
      | .ok _ s3 => .ok b' s3

/-- A complete VeriPB kernel proof, from the header to
`end pseudo-Boolean proof ;`: `parseProofFold` collecting the steps. -/
def parseProofAll (fuel : Nat) : ParseM VeriPBProof := fun s0 =>
  match parseProofFold fuel (fun (a : Array ProofStep) st => a.push st) #[] s0 with
  | .ok steps s => .ok { steps, numVars := s.vars.numVars, names := s.vars.toList } s
  | .error e s => .error e s

/-- Run `parseProofAll fuel` from `init`; an error names the number of tokens
consumed before it. -/
def runProofParser (fuel : Nat) (init : ParseState) : Except String VeriPBProof :=
  match parseProofAll fuel init with
  | .ok result _ => .ok result
  | .error e s => .error s!"{e} (at token {s.pos})"

/-- The parser state before the header of the proof `input`: the first token
read, the variable table `vt` with the count raised above every `x<N>` of the
proof, and the variable bound. -/
def parseInit (vt : VarTable) (input : String) : Except String ParseState := do
  -- Fresh names get indices above every `x<N>` of the proof, so that a name
  -- declared early never takes the index of an `x<N>` that appears later.
  -- A proof cannot introduce more variables than it has tokens, so every
  -- `x<N>` index must be below `vt.numVars + count` (`count` tokens); a larger
  -- `x<N>` would only make the checker allocate arrays of that size.
  -- The bound is `maxX + count`: fresh names start at `maxX`, and each one is
  -- at least one token, so every fresh name fits.
  -- `proofTokenStats` counts the tokens and finds the largest `x<N>` index
  -- without building the tokens.
  let (count, maxI) := proofTokenStats input
  let idxBound := vt.numVars + count
  let mut maxX := vt.numVars
  if let some i := maxI then
    if i ≥ idxBound then
      throw s!"variable index of '{firstXTokenAbove input idxBound}' too large \
        (the proof has {count} tokens)"
    maxX := max maxX (i + 1)
  let varBound := maxX + count
  let n := input.utf8ByteSize
  let a := tokenStart input n 0
  let b := if a < n then tokenStop input n a else n
  return { input, bytePos := b, cur := if a < n then tokenAt input a b else "", pos := 0,
           vars := { vt with numVars := maxX }, varBound }

/-- Parse a complete VeriPB kernel proof. `vt` holds the input formula's
named variables and variable count (see the module doc). The input is read
one token at a time (`tokenStart`, `tokenStop`); the parser holds the
current token only. -/
def parseVeriPBProofWith (vt : VarTable) (input : String) :
    Except String VeriPBProof :=
  match parseInit vt input with
  | .error e => .error e
  | .ok init => runProofParser (input.utf8ByteSize + 1) init

/-- Reference for tests only: the proof parser as it was before it read the
input one token at a time. It builds the token array `tokenize input` first,
computes the token count and the largest `x<N>` index from it, and reads the
array (with the same proof driver `runProofParser`).
`applications/difftest_parse.lean` checks that it gives the same result as
`parseVeriPBProofWith`. -/
def parseVeriPBProofWithRef (vt : VarTable) (input : String) :
    Except String VeriPBProof := do
  let tokens := tokenize input
  let idxBound := vt.numVars + tokens.size
  let mut maxX := vt.numVars
  for t in tokens do
    -- 126 = '~', 120 = 'x'
    let off := if byteAt t 0 == 126 then 1 else 0
    if byteAt t off == 120 then
      if let some i := canonXIndexAt? t off then
        if i ≥ idxBound then
          throw s!"variable index of '{t}' too large (the proof has {tokens.size} tokens)"
        maxX := max maxX (i + 1)
  let varBound := maxX + tokens.size
  runProofParser (input.utf8ByteSize + 1)
    -- `input` is read only by the end check of `parseTrailer`
    { input, bytePos := 0, cur := "", tokens, fromArray := true, pos := 0,
      vars := { vt with numVars := maxX }, varBound }

/-- Parse a proof whose formula has only `x<N>` variables. -/
def parseVeriPBProof (input : String) : Except String VeriPBProof :=
  parseVeriPBProofWith {} input

-- Variable name mapping (for CNF → PB bridge)

/-- Convert OPBLit to Sat.PB.Literal using DIMACS naming convention.
    Variable "xN" maps to PB variable (N-1) (0-indexed). -/
def opbLitToPB (lit : OPBLit) : Except String Sat.PB.Literal :=
  let extractVar (name : String) : Except String Nat :=
    if name.startsWith "x" then
      match (name.drop 1).toString.toNat? with
      | some n => if n > 0 then .ok (n - 1) else .error "variable index must be > 0"
      | none => .error s!"invalid variable name: {name}"
    else
      .error s!"expected variable name starting with 'x', got: {name}"
  match lit with
  | .pos name => do
    let idx ← extractVar name
    return .pos idx
  | .neg name => do
    let idx ← extractVar name
    return .neg idx

/-- Convert an OPBConstr to a Sat.PB.Constr. -/
def opbConstrToPB (c : OPBConstr) : Except String Sat.PB.Constr := do
  let terms ← c.terms.mapM fun t => do
    let lit ← opbLitToPB t.lit
    return (t.coeff, lit)
  return ⟨terms, c.degree⟩

-- Constraint operations (normalization, cutting planes) on `Sat.PB.Constr`

/-- Merge like terms and remove zero-coefficient terms. -/
def mergeLikeTerms (terms : List Sat.PB.Term) : List Sat.PB.Term :=
  let rec go (acc : List Sat.PB.Term) : List Sat.PB.Term → List Sat.PB.Term
    | [] => acc.reverse
    | (c, l) :: rest =>
      match acc.find? fun (_, l') => l' == l with
      | some _ =>
        let acc' := acc.map fun (c'', l') => if l' == l then (c'' + c, l') else (c'', l')
        go acc' rest
      | none => go ((c, l) :: acc) rest
  (go [] terms).filter fun (c, _) => c != 0

/-- Find the index of the first zero-coefficient term. -/
def findZeroIdx (terms : List Sat.PB.Term) : Option Nat :=
  terms.findIdx? fun (c, _) => c == 0

/-- Find indices of the first complementary pair where
`min a b ≤ degree` (required by `cancel_pair_sat`). -/
def findValidCompPairIdx (terms : List Sat.PB.Term) (degree : Nat) : Option (Nat × Nat) :=
  let rec go (i : Nat) : List Sat.PB.Term → Option (Nat × Nat)
    | [] => none
    | (a, l) :: rest =>
      match rest.findIdx? fun (_, l') => l' == l.negate with
      | some offset =>
        let j := i + 1 + offset
        let (b, _) := terms[j]!
        if min a b ≤ degree then some (i, j)
        else go (i + 1) rest
      | none => go (i + 1) rest
  go 0 terms

/-- Find indices of the first pair of terms with the same literal (not complement). -/
def findLikeTermIdx (terms : List Sat.PB.Term) : Option (Nat × Nat) :=
  let rec go (i : Nat) : List Sat.PB.Term → Option (Nat × Nat)
    | [] => none
    | (_, l) :: rest =>
      match rest.findIdx? fun (_, l') => l' == l with
      | some offset => some (i, i + 1 + offset)
      | none => go (i + 1) rest
  go 0 terms

/-- Normalization fuel: each cancel-pair step may produce a zero needing removal
    (2 fuel per pair), plus zeros and like-term merges. 4 * length + 1 is safe. -/
def normFuel (nTerms : Nat) : Nat := 4 * nTerms + 1

-- Exact array-based simulation of `normalizeConstr` (run in place of it in
-- compiled code through the kernel-checked `@[csimp]` rule
-- `NormRefine.normalizeConstr_eq_fast`, and called by the fast reflection
-- checker in ReflectFast.lean).
-- Literal codes: `2*v` for `x_v`, `2*v+1` for `¬x_v`.

/-- `while j < n && ls[j]! != x do j := j + 1`: the first position `≥ j`
holding the code `x`, or a position `≥ n`. -/
def normScanNe (ls : Array Nat) (n x : Nat) (j : Nat) : Nat :=
  if h : (j < n && ls[j]! != x) = true then normScanNe ls n x (j + 1) else j
termination_by n - j
decreasing_by simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega

/-- Scan of `normalizeArraysGeneral` for the first position `i` whose first
later complement `j` satisfies `min ≤ deg` (the loop
`while i < n && found.isNone`). -/
def normFindCompPair (cs ls : Array Nat) (n deg : Nat) (i : Nat)
    (found : Option (Nat × Nat)) : Option (Nat × Nat) :=
  if h : (i < n && found.isNone) = true then
    let comp := ls[i]! ^^^ 1
    let j := normScanNe ls n comp (i + 1)
    let found := if j < n then (if min cs[i]! cs[j]! ≤ deg then some (i, j) else found)
      else found
    normFindCompPair cs ls n deg (i + 1) found
  else found
termination_by n - i
decreasing_by simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega

/-- Scan of `normalizeArraysGeneral` for the first position with a later
occurrence of the same literal code (the loop `while i2 < n && foundL.isNone`). -/
def normFindLikePair (ls : Array Nat) (n : Nat) (i : Nat)
    (found : Option (Nat × Nat)) : Option (Nat × Nat) :=
  if h : (i < n && found.isNone) = true then
    let l := ls[i]!
    let j := normScanNe ls n l (i + 1)
    let found := if j < n then some (i, j) else found
    normFindLikePair ls n (i + 1) found
  else found
termination_by n - i
decreasing_by simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega

/-- Main loop of `normalizeArraysGeneral` (the loop `while fuel > 0`). -/
def normGeneralLoop (cs ls : Array Nat) (deg : Nat) : Nat → Array Nat × Array Nat × Nat
  | 0 => (cs, ls, deg)
  | fuel + 1 =>
    let n := cs.size
    match cs.findIdx? (· == 0) with
    | some idx =>
      normGeneralLoop (cs.eraseIdxIfInBounds idx) (ls.eraseIdxIfInBounds idx) deg fuel
    | none =>
      match normFindCompPair cs ls n deg 0 none with
      | some (pi, pj) =>
        let m := min cs[pi]! cs[pj]!
        let cs := cs.set! pi (cs[pi]! - m)
        let cs := cs.set! pj (cs[pj]! - m)
        normGeneralLoop cs ls (deg - m) fuel
      | none =>
        match normFindLikePair ls n 0 none with
        | some (qi, qj) =>
          let cs := cs.set! qi (cs[qi]! + cs[qj]!)
          normGeneralLoop (cs.eraseIdxIfInBounds qj) (ls.eraseIdxIfInBounds qj) deg fuel
        | none => (cs, ls, deg)

/-- General exact simulation of `normalizeConstr.go` on arrays with the same
priorities (drop first zero; cancel the first complementary pair whose
`min ≤ degree`; merge the first like-term pair) and O(n²) scans per pass, at
most `4n + 1` passes (cubic in the worst case). Used by
`normalizeArraysCore` when its one-pass fast path meets a cancellation that
is blocked by the degree guard (which can happen only for trivially
satisfied constraints) and if the check of the dense renaming fails (which
the renaming rules out); also called directly by
`Tests/Normalize.lean`. -/
def normalizeArraysGeneral (coeffs lits : Array Nat) (degree : Nat) :
    Array Nat × Array Nat × Nat :=
  normGeneralLoop coeffs lits degree (4 * coeffs.size + 1)

/-- Loop of `normPhaseA` from position `k` (the loop `for k in [:coeffs.size]`):
append the terms with nonzero coefficient to `cs`, `ls` and track the largest
literal code in `maxLit`. -/
def normPhaseALoop (coeffs lits : Array Nat) (k : Nat) (cs ls : Array Nat) (maxLit : Nat) :
    Array Nat × Array Nat × Nat :=
  if _ : k < coeffs.size then
    let a := coeffs[k]!
    if a != 0 then
      let l := lits[k]!
      normPhaseALoop coeffs lits (k + 1) (cs.push a) (ls.push l)
        (if l > maxLit then l else maxLit)
    else
      normPhaseALoop coeffs lits (k + 1) cs ls maxLit
  else (cs, ls, maxLit)
termination_by coeffs.size - k

/-- Phase A of `normalizeArraysCore`: drop zero coefficients and find the
largest literal code. -/
def normPhaseA (coeffs lits : Array Nat) : Array Nat × Array Nat × Nat :=
  normPhaseALoop coeffs lits 0 (Array.mkEmpty coeffs.size) (Array.mkEmpty coeffs.size) 0

/-- Loop of `normChains` from step `k` (the loop `for k in [:n]`), which
visits the positions `p = n - 1 - k` from right to left. -/
def normChainsLoop (ls : Array Nat) (n k : Nat) (head nextSame : Array Nat) :
    Array Nat × Array Nat :=
  if _ : k < n then
    let p := n - 1 - k
    let l := ls[p]!
    let nextSame := nextSame.set! p head[l]!
    let head := head.set! l p
    normChainsLoop ls n (k + 1) head nextSame
  else (head, nextSame)
termination_by n - k

/-- Occurrence chains of `normalizeArraysCore`: `head[l]` = first position
holding literal `l`, `nextSame[p]` = next position holding the same literal;
`n` = none. Returns `(head, nextSame)`. -/
def normChains (ls : Array Nat) (n L : Nat) : Array Nat × Array Nat :=
  normChainsLoop ls n 0 (Array.replicate L n) (Array.replicate n n)

-- Loop lemmas for the termination argument of `normChainWalk`.

theorem natArr_getElem!_eq (a : Array Nat) (k : Nat) : a[k]! = a[k]?.getD 0 := by
  by_cases h : k < a.size
  · simp [h]
  · simp [h]

theorem natArr_getElem!_set! (a : Array Nat) (i v j : Nat) :
    (a.set! i v)[j]! = if i = j ∧ i < a.size then v else a[j]! := by
  simp only [natArr_getElem!_eq, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases h1 : i = j
  · subst h1; by_cases h2 : i < a.size <;> simp [h2]
  · simp [h1]

theorem natArr_size_set! (a : Array Nat) (i v : Nat) : (a.set! i v).size = a.size := by
  simp [Array.set!_eq_setIfInBounds]

theorem natArr_getElem!_replicate (n v j : Nat) :
    (Array.replicate n v)[j]! = if j < n then v else 0 := by
  simp only [natArr_getElem!_eq, Array.getElem?_replicate]
  split <;> rfl

private theorem normBound_of_mem (a : Array Nat) (m k : Nat) (h : ∀ x ∈ a, x ≤ m) :
    a[k]! ≤ m := by
  rw [natArr_getElem!_eq]
  cases hk : a[k]? with
  | none => simp
  | some x => exact h x (Array.mem_of_getElem? hk)

private theorem normPhaseALoop_maxLit (coeffs lits : Array Nat) (k : Nat) (cs ls : Array Nat)
    (maxLit : Nat) (h : ∀ x ∈ ls, x ≤ maxLit) :
    ∀ x ∈ (normPhaseALoop coeffs lits k cs ls maxLit).2.1,
      x ≤ (normPhaseALoop coeffs lits k cs ls maxLit).2.2 := by
  rw [normPhaseALoop]
  by_cases hk : k < coeffs.size
  · rw [dite_eq_left hk]
    dsimp only
    by_cases ha : (coeffs[k]! != 0) = true
    · rw [ite_eq_left ha]
      apply normPhaseALoop_maxLit
      intro x hx
      rcases Array.mem_push.mp hx with hx | hx
      · have := h x hx; split <;> omega
      · split <;> omega
    · rw [ite_eq_right ha]
      exact normPhaseALoop_maxLit coeffs lits (k + 1) cs ls maxLit h
  · rw [dite_eq_right hk]
    exact h
termination_by coeffs.size - k

/-- Every literal code kept by phase A is at most the returned maximum. -/
theorem normPhaseA_maxLit (coeffs lits : Array Nat) (k : Nat) :
    (normPhaseA coeffs lits).2.1[k]! ≤ (normPhaseA coeffs lits).2.2 :=
  normBound_of_mem _ _ k
    (normPhaseALoop_maxLit coeffs lits 0 _ _ 0 (by simp [Array.mkEmpty]))

private theorem normChainsLoop_next (ls : Array Nat) (n L : Nat) (hL : ∀ k : Nat, ls[k]! < L)
    (k : Nat) (head nextSame : Array Nat) (h3 : ∀ l, l < L → n - k ≤ head[l]!)
    (h4 : ∀ p, p < n → p < nextSame[p]!) :
    ∀ p, p < n → p < (normChainsLoop ls n k head nextSame).2[p]! := by
  rw [normChainsLoop]
  by_cases hk : k < n
  · rw [dite_eq_left hk]
    dsimp only
    apply normChainsLoop_next ls n L hL (k + 1)
    · intro l hl
      rw [natArr_getElem!_set!]
      split
      · omega
      · have := h3 l hl; omega
    · intro p hp
      rw [natArr_getElem!_set!]
      split
      · have := h3 _ (hL (n - 1 - k)); omega
      · exact h4 p hp
  · rw [dite_eq_right hk]
    exact h4
termination_by n - k

/-- The next-occurrence pointers of `normChains` point strictly forward
(when every literal code is below `L`). -/
theorem normChains_next (ls : Array Nat) (n L : Nat) (hL : ∀ k : Nat, ls[k]! < L) :
    ∀ p, p < n → p < (normChains ls n L).2[p]! :=
  normChainsLoop_next ls n L hL 0 _ _
    (fun l hl => by simp [hl])
    (fun p hp => by simp [hp])

/-- Chain walk of phase B (the loop
`while j < n && (j < i || cs[j]! == 0) do j := nextSame[j]!`). -/
def normChainWalk (cs nextSame : Array Nat) (n i : Nat)
    (hns : ∀ p, p < n → p < nextSame[p]!) (j : Nat) : Nat :=
  if _h : (j < n && (j < i || cs[j]! == 0)) = true then
    normChainWalk cs nextSame n i hns nextSame[j]!
  else j
termination_by n - j
decreasing_by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at _h
  have := hns j _h.1
  omega

private theorem normChainWalk_live (cs nextSame : Array Nat) (n i : Nat)
    (hns : ∀ p, p < n → p < nextSame[p]!) (j : Nat) :
    normChainWalk cs nextSame n i hns j < n →
      i ≤ normChainWalk cs nextSame n i hns j ∧
        cs[normChainWalk cs nextSame n i hns j]! ≠ 0 := by
  induction j using normChainWalk.induct cs nextSame n i hns with
  | case1 j h ih =>
    rw [normChainWalk, dite_eq_left h]; exact ih
  | case2 j h =>
    rw [normChainWalk, dite_eq_right h]
    intro hj
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq,
      not_and, not_or] at h
    have := h hj
    omega

private theorem list_sum_set (L : List Nat) (i v : Nat) (h : i < L.length) :
    (L.set i v).sum + L[i] = L.sum + v := by
  induction L generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => simp; omega
    | succ i =>
      simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ]
      have := ih i (by simp at h; omega)
      omega

theorem normCancel_sum_lt (cs : Array Nat) (i j : Nat) (hi : i < cs.size) (hj : j < cs.size)
    (ha : cs[i]! ≠ 0) (hb : cs[j]! ≠ 0) :
    ((cs.set! i (cs[i]! - min cs[i]! cs[j]!)).set! j
      (cs[j]! - min cs[i]! cs[j]!)).toList.sum < cs.toList.sum := by
  have hi' : cs[i]! = cs.toList[i] := by simp [hi]
  have hj' : cs[j]! = cs.toList[j] := by simp [hj]
  simp only [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds]
  have h1 := list_sum_set cs.toList i (cs[i]! - min cs[i]! cs[j]!) (by simpa using hi)
  have h2 := list_sum_set (cs.toList.set i (cs[i]! - min cs[i]! cs[j]!)) j
    (cs[j]! - min cs[i]! cs[j]!) (by simpa using hj)
  rw [List.getElem_set] at h2
  split at h2
  · subst j; omega
  · rw [← hj'] at h2; rw [← hi'] at h1; omega

/-- Phase B of `normalizeArraysCore`: sequential cancellation in one forward
pass (the loop `while i < n && !blocked`). Returns the coefficients, the
degree and the flag `blocked`. -/
def normPhaseB (ls nextSame : Array Nat) (n : Nat) (hns : ∀ p, p < n → p < nextSame[p]!)
    (cs head : Array Nat) (deg i : Nat) (hcs : cs.size = n) : Array Nat × Nat × Bool :=
  if _ : i < n then
    let a := cs[i]!
    if ha : a == 0 then
      normPhaseB ls nextSame n hns cs head deg (i + 1) hcs
    else
      let comp := ls[i]! ^^^ 1
      -- first live occurrence of the complement after i; positions before i
      -- and dead positions can be skipped permanently since i only grows
      let j := normChainWalk cs nextSame n i hns head[comp]!
      let head' := head.set! comp j
      if hj : j ≥ n then
        normPhaseB ls nextSame n hns cs head' deg (i + 1) hcs
      else
        let b := cs[j]!
        let m := min a b
        if m ≤ deg then
          let cs1 := cs.set! i (a - m)
          let cs2 := cs1.set! j (b - m)
          normPhaseB ls nextSame n hns cs2 head' (deg - m) i (by simp [cs1, cs2, hcs])
        else
          (cs, deg, true)
  else (cs, deg, false)
termination_by cs.toList.sum + (n - i)
decreasing_by
  · omega
  · omega
  · have hl : i ≤ j ∧ cs[j]! ≠ 0 := normChainWalk_live cs nextSame n i hns _ (by omega)
    exact Nat.add_lt_add_right
      (normCancel_sum_lt cs i j (by omega) (by omega) (by simpa using ha) hl.2) (n - i)

/-- Phase C of `normalizeArraysCore`: merge like terms into their first
occurrence. -/
def normPhaseC (cs ls : Array Nat) (n L : Nat) : Array Nat × Array Nat := Id.run do
  let mut slot : Array Nat := Array.replicate L n
  let mut outC : Array Nat := Array.mkEmpty n
  let mut outL : Array Nat := Array.mkEmpty n
  for p in [:n] do
    let a := cs[p]!
    if a != 0 then
      let l := ls[p]!
      let s := slot[l]!
      if s == n then
        slot := slot.set! l outC.size
        outC := outC.push a
        outL := outL.push l
      else
        outC := outC.set! s (outC[s]! + a)
  return (outC, outL)

/-- Phases B and C of `normalizeArraysCore` on zero-free arrays whose literal
codes are all below `L`, in O(n + L) time (scratch arrays of size `L`).
Returns the normalized arrays and degree and the block flag (`true` iff the
one-pass path completed). Phase B replays the verified cancellation
process (for position `i`, the first later complement `j`; cancel
`min` if `min ≤ degree`) in one forward pass. As long as no cancellation
has been blocked by the degree guard, a cancellation at `i` cannot create
a complementary pair for an earlier position, so the verified restart from
position 0 is equivalent to re-examining `i`. When a blocked pair is met
(possible only for trivially satisfied constraints),
`normalizeArraysGeneral` continues from the current state. Phase C merges
like terms into their first occurrence, which is what the verified loop does
once no cancellable pair remains. -/
def normDense (cs ls : Array Nat) (degree L : Nat) (hL : ∀ k : Nat, ls[k]! < L) :
    Array Nat × Array Nat × Nat × Bool :=
  let n := cs.size
  match hC : normChains ls n L with
  | (head, nextSame) =>
    have hns : ∀ p, p < n → p < nextSame[p]! := by
      have h := normChains_next ls n L hL
      rw [hC] at h; exact h
    match normPhaseB ls nextSame n hns cs head degree 0 rfl with
    | (cs, deg, blocked) =>
      if blocked then
        let (cs', ls', d') := normalizeArraysGeneral cs ls deg
        (cs', ls', d', false)
      else
        let (outC, outL) := normPhaseC cs ls n L
        (outC, outL, deg, true)

/-! Dense renaming of literal codes. A code `l` stands for the variable
`l / 2` with polarity `l % 2`. `denseRename ls` numbers the variables of
`ls` by first occurrence (`0, 1, ...`) and returns the renamed codes `ds`
(same polarities) and the table `inv` of original variables, so that
`renCode inv ds[p] = ls[p]`. Every renamed code is below `2 * ls.size + 2`,
so the linear-time paths run with scratch arrays of size O(n) whatever the
range of the original codes. The variable numbers are kept in an
open-addressing hash table (two arrays of a power-of-two size at least
`2 * ls.size`, linear probing); below `renScanMaxLen` terms a variable is
numbered by the position of its first occurrence, found by a linear scan.
The renaming is checked as it is applied (`renCodes`); nothing about the
table or the scan is assumed by the proofs. -/

/-- Original literal code of the renamed code `d` under the variable table `inv`. -/
@[inline] def renCode (inv : Array Nat) (d : Nat) : Nat := 2 * inv[d / 2]! + d % 2

/-- Smallest power of two `c ≥ 16` with `c ≥ m` (`fuel` doublings at most). -/
def renCap (m c : Nat) : Nat → Nat
  | 0 => c
  | fuel + 1 => if c ≥ m then c else renCap m (2 * c) fuel

/-- Home slot of the variable `v` in a table with mask `mask` (multiplicative
hashing). The high bits of `v` are folded into the low ones first
(`v ^^^ (v >>> 32)`): without this, the slot depends only on the low bits of
`v`, and variables spaced `2^32` apart all collide. The constant is the left
factor: with `v * 2654435769`, definitional unfolding of `Nat.mul` recurses
on the literal and elaboration of `renCodes` does not finish.

The results of `denseRename` are exact for any hash function, since the
renaming is checked as it is applied (`renCodes`). The hash affects only the
running time: a fixed hash can still be driven into long probe sequences by
crafted variable indices. -/
@[inline] def renHash (mask v : Nat) : Nat :=
  ((2654435769 * (v ^^^ (v >>> 32))) >>> 16) &&& mask

/-- Linear probing from slot `i`: the first slot holding `key1` (the variable
plus one) or `0` (empty); `fuel` bounds the probes. -/
def renProbe (keys : Array Nat) (mask key1 : Nat) : Nat → Nat → Nat
  | i, 0 => i
  | i, fuel + 1 =>
    let k := keys[i]!
    if k == key1 || k == 0 then i else renProbe keys mask key1 ((i + 1) &&& mask) fuel

/-- Number of the variable `v` in the table (`0` if absent). -/
@[inline] def renLookup (keys vals : Array Nat) (mask v : Nat) : Nat :=
  let s := renProbe keys mask (v + 1) (renHash mask v) (mask + 1)
  if keys[s]! == v + 1 then vals[s]! else 0

/-- First pass of `denseRename` from position `k`: give every new variable
the next number. -/
def renCollect (ls : Array Nat) (mask : Nat) (k : Nat) (keys vals inv : Array Nat) :
    Array Nat × Array Nat × Array Nat :=
  if _ : k < ls.size then
    let v := ls[k]! / 2
    let s := renProbe keys mask (v + 1) (renHash mask v) (mask + 1)
    if keys[s]! == 0 then
      renCollect ls mask (k + 1) (keys.set! s (v + 1)) (vals.set! s inv.size) (inv.push v)
    else
      renCollect ls mask (k + 1) keys vals inv
  else (keys, vals, inv)
termination_by ls.size - k

/-- Second pass of `denseRename` from position `k`: the renamed code of each
position (variable number `look v` for the variable `v`), checked to be below
`B` and to map back to the original code; `none` if a check fails (which the
construction of `look` and `inv` rules out). -/
@[specialize] def renCodes (look : Nat → Nat) (ls inv : Array Nat) (B k : Nat)
    (acc : Array Nat) : Option (Array Nat) :=
  if _ : k < ls.size then
    let l := ls[k]!
    let d := 2 * look (l / 2) + l % 2
    if d < B && renCode inv d == l then renCodes look ls inv B (k + 1) (acc.push d)
    else none
  else some acc
termination_by ls.size - k

/-- First position `q ≥ k` whose literal code has the variable `v`
(`ls.size` if there is none). -/
def renFirstVar (ls : Array Nat) (v k : Nat) : Nat :=
  if _ : k < ls.size then
    if ls[k]! / 2 == v then k else renFirstVar ls v (k + 1)
  else ls.size
termination_by ls.size - k

/-- Number of terms below which `denseRename` numbers each variable by the
position of its first occurrence (a linear scan, O(n²) comparisons and no
hash table) instead of using the hash table. -/
def renScanMaxLen : Nat := 32

/-- Dense renaming of the literal codes `ls` (see above): `some (ds, inv)`.
Below `renScanMaxLen` terms the variable of position `p` gets the number of
the first position `q` with the same variable (`renFirstVar`), and `inv` is
the variable of each position; otherwise the hash table numbers the
variables by first occurrence. Both are checked by `renCodes`. -/
def denseRename (ls : Array Nat) : Option (Array Nat × Array Nat) :=
  if ls.size < renScanMaxLen then
    let inv := ls.map (· / 2)
    match renCodes (fun v => renFirstVar ls v 0) ls inv (2 * ls.size + 2) 0
      (Array.mkEmpty ls.size) with
    | some ds => some (ds, inv)
    | none => none
  else
    let cap := renCap (2 * ls.size) 16 64
    let mask := cap - 1
    let (keys, vals, inv) := renCollect ls mask 0 (Array.replicate cap 0) (Array.replicate cap 0)
      (Array.mkEmpty ls.size)
    match renCodes (renLookup keys vals mask) ls inv (2 * ls.size + 2) 0
      (Array.mkEmpty ls.size) with
    | some ds => some (ds, inv)
    | none => none

private theorem renCodes_bound (look : Nat → Nat) (ls inv : Array Nat) (B : Nat)
    (k : Nat) (acc ds : Array Nat) (hacc : ∀ j : Nat, acc[j]! < B)
    (h : renCodes look ls inv B k acc = some ds) : ∀ j : Nat, ds[j]! < B := by
  rw [renCodes] at h
  by_cases hk : k < ls.size
  · rw [dite_eq_left hk] at h
    dsimp only at h
    split at h
    · rename_i hc
      apply renCodes_bound look ls inv B (k + 1) _ ds _ h
      intro j
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rw [natArr_getElem!_eq, Array.getElem?_push]
      split
      · simpa using hc.1
      · have := hacc j; rw [natArr_getElem!_eq] at this; exact this
    · cases h
  · rw [dite_eq_right hk] at h
    cases h; exact hacc
termination_by ls.size - k

/-- Every code returned by `denseRename ls` is below `2 * ls.size + 2`. -/
theorem denseRename_bound (ls ds inv : Array Nat) (h : denseRename ls = some (ds, inv)) :
    ∀ j : Nat, ds[j]! < 2 * ls.size + 2 := by
  unfold denseRename at h
  dsimp only at h
  split at h
  · split at h
    · rename_i ds' hds
      cases h
      exact renCodes_bound _ ls _ _ 0 _ _ (fun j => by simp) hds
    · cases h
  · split at h
    · rename_i ds' hds
      cases h
      exact renCodes_bound _ ls _ _ 0 _ _ (fun j => by simp) hds
    · cases h

/-- A term count below which `Fast.isBlock` tests sparse literal codes by a
pairwise scan instead of renaming them first. -/
def normRenameMinLen : Nat := 32

/-- `true` iff every renamed code from position `k` on has the variable
number of its own position, that is, each variable occurs once (the
renaming numbers variables by first occurrence). -/
def renIdentity (ds : Array Nat) (k : Nat) : Bool :=
  if _ : k < ds.size then ds[k]! / 2 == k && renIdentity ds (k + 1) else true
termination_by ds.size - k

/-- `true` iff the literal codes below `L` are dense enough for scratch
arrays of size `L` in a constraint with `n` terms (no renaming): `L` at most
`n² + 8` (as before the renaming existed) and at most `16 n + 256`. -/
@[inline] def normDenseOk (n L : Nat) : Bool := L ≤ n * n + 8 && L ≤ 16 * n + 256

/-- Exact simulation of `normalizeConstr` on parallel arrays (coefficients,
literal codes). Returns the normalized arrays and degree, in the same term
order as the verified definition, and a flag that is `true` iff the
one-pass fast path completed, in which case the result is a *block* (no
zero coefficient, no repeated literal, no complementary pair).

Phase A drops zero coefficients and finds the largest literal code. When
the codes are dense (`normDenseOk`), `normDense` runs on the arrays
directly; otherwise it runs on the densely renamed codes (`denseRename`)
and the output codes are mapped back, so the time is linear in the number
of terms (plus the renaming: a hash table, or below `renScanMaxLen` terms a
quadratic scan without allocation) whatever the variable range. When the
renaming shows that every variable occurs once (`renIdentity`), the
zero-free arrays are returned as they are. The general
algorithm `normalizeArraysGeneral` (O(n²) per pass, at most `4n + 1` passes)
runs only after a cancellation blocked by the degree guard and if the check
of the renaming fails (which the renaming rules out).
Proved equal to the verified normalizer (`NormRefine.normalizeArraysCore_eq`)
and property-tested against a verbatim copy of `normalizeConstr`
(`Tests/Normalize.lean`). -/
def normalizeArraysCore (coeffs lits : Array Nat) (degree : Nat) :
    Array Nat × Array Nat × Nat × Bool :=
  match hA : normPhaseA coeffs lits with
  | (cs, ls, maxLit) =>
    let n := cs.size
    if normDenseOk n (maxLit + 2) then
      normDense cs ls degree (maxLit + 2) (fun k => by
        have := normPhaseA_maxLit coeffs lits k
        rw [hA] at this; simp only at this; omega)
    else
      match hR : denseRename ls with
      | some (ds, inv) =>
        -- every variable occurs once: no zero, no repeated literal, no
        -- complementary pair, so the input is already normalized (a block)
        if renIdentity ds 0 then (cs, ls, degree, true) else
        match normDense cs ds degree (2 * ls.size + 3)
          (fun k => Nat.lt_succ_of_lt (denseRename_bound ls ds inv hR k)) with
        | (outC, outD, d', b) => (outC, outD.map (renCode inv), d', b)
      | none =>
        let (cs', ls', d') := normalizeArraysGeneral cs ls degree
        (cs', ls', d', false)

/-- `normalizeArraysCore` without the block flag. -/
def normalizeArrays (coeffs lits : Array Nat) (degree : Nat) :
    Array Nat × Array Nat × Nat :=
  let (cs, ls, d, _) := normalizeArraysCore coeffs lits degree
  (cs, ls, d)

/-- Literal code used by `normalizeArrays`: `2*v` positive, `2*v+1` negative. -/
@[inline] def litCode : Sat.PB.Literal → Nat
  | .pos v => 2 * v
  | .neg v => 2 * v + 1

/-- Inverse of `litCode`. -/
@[inline] def litOfCode (l : Nat) : Sat.PB.Literal :=
  if l % 2 == 0 then .pos (l / 2) else .neg (l / 2)

-- Runtime implementation of `normalizeConstr` (exact, see `normalizeArrays`).
-- The `@[csimp]` theorem `NormRefine.normalizeConstr_eq_fast`
-- (NormalizeRefine.lean) proves `normalizeConstr = normalizeConstrFast`, and
-- the compiler then replaces `normalizeConstr` by this function in every
-- definition compiled in a module that imports NormalizeRefine. The
-- definitions of this file are compiled before that theorem exists; none of
-- them calls `normalizeConstr`.
def normalizeConstrFast (c : Sat.PB.Constr) : Sat.PB.Constr :=
  let ts := c.terms.toArray
  let (cs, ls, d) := normalizeArrays (ts.map (·.1)) (ts.map (litCode ·.2)) c.degree
  let terms := (List.range cs.size).map fun i => (cs[i]!, litOfCode ls[i]!)
  ⟨terms, d⟩

/-- Normalize a PB constraint: remove zeros, cancel complementary pairs (with
    `min a b ≤ degree` guard matching Expr-level `buildNormalization`), merge like terms.
    Uses the same iterative approach as the metaprogram layer to ensure consistency.
    Compiled code of modules that import `PBCatcher.NormalizeRefine` runs
    `normalizeConstrFast` instead, by the proved `@[csimp]` rule
    `NormRefine.normalizeConstr_eq_fast`. -/
def normalizeConstr (c : Sat.PB.Constr) : Sat.PB.Constr :=
  let rec go (fuel : Nat) (terms : List Sat.PB.Term) (degree : Nat) : Sat.PB.Constr :=
    match fuel with
    | 0 => ⟨terms, degree⟩
    | n + 1 =>
      -- Priority 1: remove zero-coefficient terms
      match findZeroIdx terms with
      | some idx =>
        let pre := terms.take idx
        let post := terms.drop (idx + 1)
        go n (pre ++ post) degree
      | none =>
        -- Priority 2: cancel complementary pairs (only if min a b ≤ degree)
        match findValidCompPairIdx terms degree with
        | some (i, j) =>
          if hi : i < terms.length then
            if hj : j < terms.length then
              if _hij : i < j then
                if _hlit : terms[j].2 == terms[i].2.negate then
                  if _hle : min terms[i].1 terms[j].1 ≤ degree then
                    let pre := terms.take i
                    let mid := (terms.drop (i + 1)).take (j - i - 1)
                    let post := terms.drop (j + 1)
                    go n (pre ++ (terms[i].1 - min terms[i].1 terms[j].1,
                            terms[i].2) :: mid ++
                          (terms[j].1 - min terms[i].1 terms[j].1,
                            terms[i].2.negate) :: post)
                      (degree - min terms[i].1 terms[j].1)
                  else ⟨terms, degree⟩
                else ⟨terms, degree⟩
              else ⟨terms, degree⟩
            else ⟨terms, degree⟩
          else ⟨terms, degree⟩
        | none =>
          -- Priority 3: merge like terms
          match findLikeTermIdx terms with
          | some (i, j) =>
            if hi : i < terms.length then
              if hj : j < terms.length then
                if _hij : i < j then
                  if _hlit : terms[j].2 == terms[i].2 then
                    let pre := terms.take i
                    let mid := (terms.drop (i + 1)).take (j - i - 1)
                    let post := terms.drop (j + 1)
                    go n (pre ++ (terms[i].1 + terms[j].1,
                            terms[i].2) :: mid ++ post) degree
                  else ⟨terms, degree⟩
                else ⟨terms, degree⟩
              else ⟨terms, degree⟩
            else ⟨terms, degree⟩
          | none => ⟨terms, degree⟩
  -- Fuel: each step reduces terms or zeros; 4 * length + 1 is a safe bound.
  go (normFuel c.terms.length) c.terms c.degree

/-- Add two PB constraints. -/
def addConstrs (c1 c2 : Sat.PB.Constr) : Sat.PB.Constr :=
  ⟨c1.terms ++ c2.terms, c1.degree + c2.degree⟩

/-- Multiply a PB constraint by a positive integer. -/
def mulConstr (c : Sat.PB.Constr) (k : Nat) : Sat.PB.Constr :=
  ⟨c.terms.map fun (a, l) => (k * a, l), k * c.degree⟩

/-- Divide a PB constraint by a positive integer (ceiling). -/
def divConstr (c : Sat.PB.Constr) (k : Nat) : Sat.PB.Constr :=
  ⟨c.terms.map fun (a, l) => (Sat.PB.ceilDiv a k, l), Sat.PB.ceilDiv c.degree k⟩

/-- Saturate a PB constraint: cap coefficients at the degree. -/
def saturateConstr (c : Sat.PB.Constr) : Sat.PB.Constr :=
  ⟨c.terms.map fun (a, l) => (min a c.degree, l), c.degree⟩

/-- Weaken a constraint by a variable (VeriPB `x w`): remove every term of
the variable and subtract the removed coefficients from the degree
(truncated at 0, so a coefficient above the degree gives the trivial
constraint). A variable that does not occur is a no-op. Callers apply this
to the normalized operand, as VeriPB does. -/
def weakenConstr (c : Sat.PB.Constr) (varIdx : Nat) : Sat.PB.Constr :=
  ⟨c.terms.filter fun t => !(t.2.var == varIdx),
   c.degree - Sat.PB.coeffSumR (c.terms.filter fun t => t.2.var == varIdx)⟩

-- RUP via multiply-add-normalize

/-- Find a complementary literal pair between accumulator and hint:
    a literal `l` in acc whose negation `l.negate` appears in hint.
    Returns `(coeffInAcc, coeffInHint, literal in acc)`. -/
def findCompLitPair (acc hint : Sat.PB.Constr) :
    Option (Nat × Nat × Sat.PB.Literal) :=
  acc.terms.findSome? fun (ca, la) =>
    hint.terms.findSome? fun (ch, lh) =>
      if la.var == lh.var && la != lh then some (ca, ch, la)
      else none

-- Solution evaluation for SAT/BOUNDS conclusions

/-- Evaluate a literal under a total assignment (array of Bools). -/
def evalLitBool (asgn : Array Bool) (l : Sat.PB.Literal) : Bool :=
  match l with
  | .pos i => if h : i < asgn.size then asgn[i] else false
  | .neg i => if h : i < asgn.size then !asgn[i] else true

/-- Evaluate a PB constraint under a total assignment. Returns true if satisfied. -/
def evalConstrBool (asgn : Array Bool) (c : Sat.PB.Constr) : Bool :=
  let sum := c.terms.foldl (init := 0) fun acc (a, l) =>
    acc + if evalLitBool asgn l then a else 0
  sum >= c.degree

/-- Evaluate the objective function on an assignment. -/
def evalObjective (asgn : Array Bool) (obj : Sat.PB.Constr) : Nat :=
  obj.terms.foldl (init := 0) fun acc (a, l) =>
    acc + if evalLitBool asgn l then a else 0

-- PB unit propagation for RUP verification

/-- Evaluate a literal under a partial assignment. -/
def evalLitPartial (asgn : Array (Option Bool))
    (l : Sat.PB.Literal) : Option Bool :=
  match l with
  | .pos i => if h : i < asgn.size then asgn[i] else none
  | .neg i => if h : i < asgn.size then asgn[i].map (!·) else none

/-- Result of propagating a single constraint. -/
inductive PropResult where
  | conflict
  | propagated (forced : List (Sat.PB.Literal × Bool))
  | noPropagation
  deriving Repr

/-- Try to propagate a constraint under a partial assignment.
    Returns forced assignments or conflict. -/
def pbPropagate (asgn : Array (Option Bool))
    (c : Sat.PB.Constr) : PropResult := Id.run do
  -- Compute slack = (sum of coeffs for true/unassigned lits) - degree
  let mut totalActive : Nat := 0
  for (a, l) in c.terms do
    match evalLitPartial asgn l with
    | some false => pure () -- falsified, contributes 0
    | _ => totalActive := totalActive + a -- true or unassigned
  if totalActive < c.degree then return .conflict
  let slack := totalActive - c.degree
  -- Find unassigned literals with coefficient > slack
  let mut forced : List (Sat.PB.Literal × Bool) := []
  for (a, l) in c.terms do
    match evalLitPartial asgn l with
    | none =>
      if a > slack then forced := (l, true) :: forced
    | some false => pure ()
    | _ => pure ()
  if forced.isEmpty then .noPropagation
  else .propagated forced.reverse

/-- Run PB unit propagation for a RUP step.
    Returns the index of the conflicting hint (0-based).
    Takes a lookup function to avoid copying the constraint database. -/
def findConflictHint (negConstr : Sat.PB.Constr)
    (hints : List RupHint) (lookupConstr : Nat → Option Sat.PB.Constr)
    (numVars : Nat) : Except String Nat := do
  -- Resolve all hints to constraints upfront (can fail)
  let hintConstrs ← hints.mapM fun h =>
    match h with
    | .negC => .ok negConstr
    | .id n => match lookupConstr n with
      | some c => .ok c
      | none => .error s!"RUP hint {n} not found"
  let hintArr := hintConstrs.toArray
  -- Run propagation loop imperatively
  let result : Option Nat := Id.run do
    let mut asgn : Array (Option Bool) := .replicate numVars none
    let mut conflictIdx : Option Nat := none
    let mut changed := true
    while changed do
      changed := false
      for i in List.range hintArr.size do
        if conflictIdx.isSome then break
        let hintC := hintArr[i]!
        match pbPropagate asgn hintC with
        | .conflict => conflictIdx := some i
        | .propagated forced =>
          changed := true
          for (l, val) in forced do
            if conflictIdx.isSome then break
            let varIdx := l.var
            let actualVal := match l with
              | .pos _ => val
              | .neg _ => !val
            if varIdx < asgn.size then
              match asgn[varIdx]! with
              | some existing =>
                if existing != actualVal then
                  -- Contradictory assignment → conflict at this hint
                  conflictIdx := some i
              | none =>
                asgn := asgn.set! varIdx (some actualVal)
        | .noPropagation => pure ()
    return conflictIdx
  match result with
  | some idx => .ok idx
  | none => .error "RUP: propagation did not reach conflict"

-- Pol RPN evaluator with mixed stack

/-- RPN stack element: either a constraint or a raw integer. -/
inductive StackElem where
  | constr : Sat.PB.Constr → StackElem
  | nat : Nat → StackElem
  deriving Repr

-- Metaprogram layer: Expr-level proof construction

open Lean Lean.Meta Lean.Elab Lean.Elab.Command

/-- ToExpr for Sat.PB.Literal. -/
instance : ToExpr Sat.PB.Literal where
  toTypeExpr := mkConst ``Sat.PB.Literal
  toExpr
    | .pos i => mkApp (mkConst ``Sat.PB.Literal.pos) (mkRawNatLit i)
    | .neg i => mkApp (mkConst ``Sat.PB.Literal.neg) (mkRawNatLit i)

/-- Build a `List Sat.PB.Term` expression from data. -/
def buildTermListExpr (terms : List Sat.PB.Term) : Expr :=
  let termType := mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``Nat) (mkConst ``Sat.PB.Literal)
  let nil := mkApp (mkConst ``List.nil [.zero]) termType
  let cons := mkApp (mkConst ``List.cons [.zero]) termType
  terms.foldr (fun (c, l) acc =>
    let pair := mkApp4 (mkConst ``Prod.mk [.zero, .zero])
      (mkConst ``Nat) (mkConst ``Sat.PB.Literal) (mkRawNatLit c) (toExpr l)
    mkApp2 cons pair acc
  ) nil

/-- Build a `PB.Constr` expression from data. -/
def buildConstrExpr (c : Sat.PB.Constr) : Expr :=
  mkApp2 (mkConst ``Sat.PB.Constr.mk) (buildTermListExpr c.terms) (mkRawNatLit c.degree)

/-- A stored constraint with data, Lean expression, and proof. -/
structure StoredConstr where
  constr : Sat.PB.Constr
  expr   : Expr  -- Lean expression of type `PB.Constr`
  proof  : Expr  -- proof of type `PB.PBFmla.proof ctx constr`

/-- Build a PBFmla expression from an array of constraint arrays (balanced tree). -/
def buildConj (constrs : Array Sat.PB.Constr) (start stop : Nat) : Except String Expr :=
  match h : stop - start with
  | 0 => .error "buildConj: empty formula (start == stop)"
  | 1 =>
    match constrs[start]? with
    | some c => .ok <| mkApp (mkConst ``Sat.PB.PBFmla.one) (buildConstrExpr c)
    | none => .error s!"buildConj: index {start} out of bounds"
  | len + 2 =>
    let mid := start + (len + 2) / 2
    do
      let left ← buildConj constrs start mid
      let right ← buildConj constrs mid stop
      .ok <| mkApp2 (mkConst ``Sat.PB.PBFmla.and) left right
termination_by stop - start

/-- Extract proofs for each input constraint via subsumption (like LRAT's buildClauses). -/
def buildClauses (constrs : Array Sat.PB.Constr) (ctx : Expr) (start stop : Nat)
    (f p : Expr) (accum : Nat × Std.HashMap Nat StoredConstr) :
    Except String (Nat × Std.HashMap Nat StoredConstr) :=
  match h : stop - start with
  | 0 => .error "buildClauses: empty range"
  | 1 =>
    match constrs[start]? with
    | some c =>
      let cExpr := f.appArg!
      let proof := mkApp3 (mkConst ``Sat.PB.PBFmla.proof_of_subsumes) ctx cExpr p
      let n := accum.1 + 1
      .ok (n, accum.2.insert n { constr := c, expr := cExpr, proof })
    | none => .error s!"buildClauses: index {start} out of bounds"
  | len + 2 =>
    let mid := start + (len + 2) / 2
    let f₁ := f.appFn!.appArg!
    let f₂ := f.appArg!
    let p₁ := mkApp4 (mkConst ``Sat.PB.PBFmla.subsumes_left) ctx f₁ f₂ p
    let p₂ := mkApp4 (mkConst ``Sat.PB.PBFmla.subsumes_right) ctx f₁ f₂ p
    do
      let accum ← buildClauses constrs ctx start mid f₁ p₁ accum
      buildClauses constrs ctx mid stop f₂ p₂ accum
termination_by stop - start

-- Normalization Expr builder

/-- Build a kernel-checkable proof of `a ≤ b` for concrete Nat literals. -/
def mkNatLeProof (a b : Nat) : Expr :=
  let natLitA := mkRawNatLit a
  let natLitB := mkRawNatLit b
  let leProp := mkApp2
    (mkApp2 (mkConst ``LE.le [.zero]) (mkConst ``Nat) (mkConst ``instLENat))
    natLitA natLitB
  let decInst := mkApp2 (mkConst ``Nat.decLe) natLitA natLitB
  let rflProof := mkApp2
    (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool)
    (mkConst ``Bool.true)
  let decideProp :=
    mkApp2 (mkConst ``Decidable.decide) leProp decInst
  let eqType := mkApp3
    (mkConst ``Eq [.succ .zero]) (mkConst ``Bool)
    decideProp (mkConst ``Bool.true)
  let idProof :=
    mkApp2 (mkConst ``id [.zero]) eqType rflProof
  mkApp3 (mkConst ``of_decide_eq_true) leProp decInst idProof

/-- Build a kernel-checkable proof of `a < b` for concrete Nat literals.
Constructs: `of_decide_eq_true (Nat.decLt a b) (Eq.refl true)` -/
def mkNatLtProof (a b : Nat) : Expr :=
  let natLitA := mkRawNatLit a
  let natLitB := mkRawNatLit b
  let ltProp := mkApp2
    (mkApp2 (mkConst ``LT.lt [.zero])
      (mkConst ``Nat) (mkConst ``instLTNat))
    natLitA natLitB
  let decInst :=
    mkApp2 (mkConst ``Nat.decLt) natLitA natLitB
  let rflProof := mkApp2
    (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool)
    (mkConst ``Bool.true)
  let decideProp :=
    mkApp2 (mkConst ``Decidable.decide) ltProp decInst
  let eqType := mkApp3
    (mkConst ``Eq [.succ .zero]) (mkConst ``Bool)
    decideProp (mkConst ``Bool.true)
  let idProof :=
    mkApp2 (mkConst ``id [.zero]) eqType rflProof
  mkApp3 (mkConst ``of_decide_eq_true) ltProp decInst idProof

/-- Apply one remove-zero step, building the Expr proof using `PB.remove_zero_sat`.
    Proof type: `∀ v, allSat v ctx → newConstr.sat v`
    Built from: `fun v hv => remove_zero_sat v pre post l d (prevProof v hv)` -/
def buildRemoveZero (idx : Nat) (terms : List Sat.PB.Term) (degree : Nat)
    (proofExpr : Expr) (ctx : Expr) : List Sat.PB.Term × Nat × Expr × Expr :=
  let pre := terms.take idx
  let post := terms.drop (idx + 1)
  let (_, l) := terms[idx]!
  let preExpr := buildTermListExpr pre
  let postExpr := buildTermListExpr post
  let lExpr := toExpr l
  let dExpr := mkRawNatLit degree
  let vTy := mkConst ``Sat.PB.Valuation
  let allSatTy := mkApp2 (mkConst ``Sat.PB.PBFmla.allSat) (mkBVar 0) ctx
  let body := mkApp6 (mkConst ``Sat.PB.remove_zero_sat)
    (mkBVar 1) preExpr postExpr lExpr dExpr
    (mkApp2 proofExpr (mkBVar 1) (mkBVar 0))
  let newProof := mkLambda `v .default vTy <| mkLambda `hv .default allSatTy body
  let newTerms := pre ++ post
  let newExpr := buildConstrExpr ⟨newTerms, degree⟩
  (newTerms, degree, newExpr, newProof)

/-- Apply one cancel-pair step, building the Expr proof using `PB.cancel_pair_sat`.
    `idx1 < idx2`, terms[idx1] = (a, l), terms[idx2] = (b, l.negate). -/
def buildCancelPair (idx1 idx2 : Nat) (terms : List Sat.PB.Term) (degree : Nat)
    (proofExpr : Expr) (ctx : Expr) : List Sat.PB.Term × Nat × Expr × Expr :=
  let pre := terms.take idx1
  let (a, l) := terms[idx1]!
  let mid := (terms.drop (idx1 + 1)).take (idx2 - idx1 - 1)
  let (b, _) := terms[idx2]!
  let post := terms.drop (idx2 + 1)
  let m := min a b
  let preExpr := buildTermListExpr pre
  let midExpr := buildTermListExpr mid
  let postExpr := buildTermListExpr post
  let lExpr := toExpr l
  let aExpr := mkRawNatLit a
  let bExpr := mkRawNatLit b
  let dExpr := mkRawNatLit degree
  let hleProof := mkNatLeProof m degree
  let vTy := mkConst ``Sat.PB.Valuation
  let allSatTy := mkApp2 (mkConst ``Sat.PB.PBFmla.allSat) (mkBVar 0) ctx
  let body := mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp
    (mkConst ``Sat.PB.cancel_pair_sat)
    (mkBVar 1)) preExpr) midExpr) postExpr) lExpr) aExpr) bExpr) dExpr) hleProof)
    (mkApp2 proofExpr (mkBVar 1) (mkBVar 0))
  let newProof := mkLambda `v .default vTy <| mkLambda `hv .default allSatTy body
  let newTerms := pre ++ (a - m, l) :: mid ++ (b - m, l.negate) :: post
  let newDegree := degree - m
  let newExpr := buildConstrExpr ⟨newTerms, newDegree⟩
  (newTerms, newDegree, newExpr, newProof)

/-- Apply one merge-terms step, building the Expr proof using `PB.merge_terms_sat`.
    `idx1 < idx2`, terms[idx1] = (a, l), terms[idx2] = (b, l) (same literal). -/
def buildMergeTerms (idx1 idx2 : Nat) (terms : List Sat.PB.Term) (degree : Nat)
    (proofExpr : Expr) (ctx : Expr) : List Sat.PB.Term × Nat × Expr × Expr :=
  let pre := terms.take idx1
  let (a, l) := terms[idx1]!
  let mid := (terms.drop (idx1 + 1)).take (idx2 - idx1 - 1)
  let (b, _) := terms[idx2]!
  let post := terms.drop (idx2 + 1)
  let preExpr := buildTermListExpr pre
  let midExpr := buildTermListExpr mid
  let postExpr := buildTermListExpr post
  let lExpr := toExpr l
  let aExpr := mkRawNatLit a
  let bExpr := mkRawNatLit b
  let dExpr := mkRawNatLit degree
  let vTy := mkConst ``Sat.PB.Valuation
  let allSatTy := mkApp2 (mkConst ``Sat.PB.PBFmla.allSat) (mkBVar 0) ctx
  let body := mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp
    (mkConst ``Sat.PB.merge_terms_sat)
    (mkBVar 1)) preExpr) midExpr) postExpr) lExpr) aExpr) bExpr
  let body := mkApp2 body dExpr (mkApp2 proofExpr (mkBVar 1) (mkBVar 0))
  let newProof := mkLambda `v .default vTy <| mkLambda `hv .default allSatTy body
  let newTerms := pre ++ (a + b, l) :: mid ++ post
  let newExpr := buildConstrExpr ⟨newTerms, degree⟩
  (newTerms, degree, newExpr, newProof)

/-- Normalize a constraint by iteratively removing zeros and canceling
    complementary pairs, building kernel-verified proof at each step. -/
def buildNormalization (rawConstr : Sat.PB.Constr) (rawExpr : Expr)
    (rawProof : Expr) (ctx : Expr) :
    Sat.PB.Constr × Expr × Expr :=
  let rec go (fuel : Nat) (terms : List Sat.PB.Term) (degree : Nat)
      (constrExpr proofExpr : Expr) : Sat.PB.Constr × Expr × Expr :=
    match fuel with
    | 0 => (⟨terms, degree⟩, constrExpr, proofExpr)
    | n + 1 =>
      -- Priority 1: remove zero-coefficient terms
      match findZeroIdx terms with
      | some idx =>
        let (t', d', e', p') := buildRemoveZero idx terms degree proofExpr ctx
        go n t' d' e' p'
      | none =>
        -- Priority 2: cancel complementary pairs (only if min a b ≤ degree)
        match findValidCompPairIdx terms degree with
        | some (i, j) =>
          let (t', d', e', p') := buildCancelPair i j terms degree proofExpr ctx
          go n t' d' e' p'
        | none =>
          -- Priority 3: merge like terms
          match findLikeTermIdx terms with
          | some (i, j) =>
            let (t', d', e', p') := buildMergeTerms i j terms degree proofExpr ctx
            go n t' d' e' p'
          | none =>
            -- Fully normalized
            (⟨terms, degree⟩, constrExpr, proofExpr)
  -- Fuel bound: each cancel-pair step may produce a zero that needs a second step to remove
  -- (2 fuel per pair), plus initial zeros and like-term merges. 4 * length + 1 is a safe bound.
  go (normFuel rawConstr.terms.length) rawConstr.terms rawConstr.degree rawExpr rawProof

-- Direct normalization (for RUP: produces c.sat v proofs, not wrapped)

/-- Expr-level weakening by a variable: remove the terms of `varIdx` one at
a time, each step justified by `Sat.PB.weaken_term_sat`. Returns the final
constraint and its proof `fun v hv => ...`. `fuel` bounds the number of
removals (the number of terms suffices). -/
def buildWeakenVar (varIdx : Nat) (ctx : Expr) : Nat → Sat.PB.Constr → Expr →
    Sat.PB.Constr × Expr
  | 0, cur, curProof => (cur, curProof)
  | fuel + 1, cur, curProof =>
    match cur.terms.findIdx? fun (_, l) => l.var == varIdx with
    | none => (cur, curProof)
    | some idx =>
      let pre := cur.terms.take idx
      let (a, l) := cur.terms[idx]!
      let post := cur.terms.drop (idx + 1)
      let vTy := mkConst ``Sat.PB.Valuation
      let allSatTy := mkApp2 (mkConst ``Sat.PB.PBFmla.allSat) (mkBVar 0) ctx
      -- weaken_term_sat v pre post a l d (curProof v hv)
      let body := mkApp7 (mkConst ``Sat.PB.weaken_term_sat)
        (mkBVar 1) (buildTermListExpr pre) (buildTermListExpr post)
        (mkRawNatLit a) (toExpr l) (mkRawNatLit cur.degree)
        (mkApp2 curProof (mkBVar 1) (mkBVar 0))
      let proof := mkLambda `v .default vTy <|
        mkLambda `hv .default allSatTy body
      buildWeakenVar varIdx ctx fuel ⟨pre ++ post, cur.degree - a⟩ proof

/-- Remove a zero-coefficient term, producing a direct `c.sat v` proof.
    `vExpr` is the expression for the valuation variable `v`. -/
def buildRemoveZeroDirect (idx : Nat) (terms : List Sat.PB.Term) (degree : Nat)
    (proofExpr : Expr) (vExpr : Expr) : List Sat.PB.Term × Nat × Expr × Expr :=
  let pre := terms.take idx
  let post := terms.drop (idx + 1)
  let (_, l) := terms[idx]!
  let preExpr := buildTermListExpr pre
  let postExpr := buildTermListExpr post
  let lExpr := toExpr l
  let dExpr := mkRawNatLit degree
  let body := mkApp6 (mkConst ``Sat.PB.remove_zero_sat) vExpr preExpr postExpr lExpr dExpr proofExpr
  let newTerms := pre ++ post
  let newExpr := buildConstrExpr ⟨newTerms, degree⟩
  (newTerms, degree, newExpr, body)

/-- Cancel a complementary pair, producing a direct `c.sat v` proof. -/
def buildCancelPairDirect (idx1 idx2 : Nat) (terms : List Sat.PB.Term) (degree : Nat)
    (proofExpr : Expr) (vExpr : Expr) : List Sat.PB.Term × Nat × Expr × Expr :=
  let pre := terms.take idx1
  let (a, l) := terms[idx1]!
  let mid := (terms.drop (idx1 + 1)).take (idx2 - idx1 - 1)
  let (b, _) := terms[idx2]!
  let post := terms.drop (idx2 + 1)
  let m := min a b
  let preExpr := buildTermListExpr pre
  let midExpr := buildTermListExpr mid
  let postExpr := buildTermListExpr post
  let lExpr := toExpr l
  let aExpr := mkRawNatLit a
  let bExpr := mkRawNatLit b
  let dExpr := mkRawNatLit degree
  let hleProof := mkNatLeProof m degree
  let body := mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp
    (mkConst ``Sat.PB.cancel_pair_sat)
    vExpr) preExpr) midExpr) postExpr) lExpr) aExpr) bExpr) dExpr) hleProof) proofExpr
  let newTerms := pre ++ (a - m, l) :: mid ++ (b - m, l.negate) :: post
  let newDegree := degree - m
  let newExpr := buildConstrExpr ⟨newTerms, newDegree⟩
  (newTerms, newDegree, newExpr, body)

/-- Merge like terms, producing a direct `c.sat v` proof. -/
def buildMergeTermsDirect (idx1 idx2 : Nat) (terms : List Sat.PB.Term) (degree : Nat)
    (proofExpr : Expr) (vExpr : Expr) : List Sat.PB.Term × Nat × Expr × Expr :=
  let pre := terms.take idx1
  let (a, l) := terms[idx1]!
  let mid := (terms.drop (idx1 + 1)).take (idx2 - idx1 - 1)
  let (b, _) := terms[idx2]!
  let post := terms.drop (idx2 + 1)
  let preExpr := buildTermListExpr pre
  let midExpr := buildTermListExpr mid
  let postExpr := buildTermListExpr post
  let lExpr := toExpr l
  let aExpr := mkRawNatLit a
  let bExpr := mkRawNatLit b
  let dExpr := mkRawNatLit degree
  let body := mkApp (mkApp (mkApp (mkApp (mkApp (mkApp (mkApp
    (mkConst ``Sat.PB.merge_terms_sat)
    vExpr) preExpr) midExpr) postExpr) lExpr) aExpr) bExpr
  let body := mkApp2 body dExpr proofExpr
  let newTerms := pre ++ (a + b, l) :: mid ++ post
  let newExpr := buildConstrExpr ⟨newTerms, degree⟩
  (newTerms, degree, newExpr, body)

/-- Normalize a constraint with direct `c.sat v` proofs (for RUP). -/
def buildNormDirect (rawConstr : Sat.PB.Constr) (rawExpr : Expr)
    (rawProof : Expr) (vExpr : Expr) :
    Sat.PB.Constr × Expr × Expr :=
  let rec go (fuel : Nat) (terms : List Sat.PB.Term) (degree : Nat)
      (constrExpr proofExpr : Expr) : Sat.PB.Constr × Expr × Expr :=
    match fuel with
    | 0 => (⟨terms, degree⟩, constrExpr, proofExpr)
    | n + 1 =>
      match findZeroIdx terms with
      | some idx =>
        let (t', d', e', p') := buildRemoveZeroDirect idx terms degree proofExpr vExpr
        go n t' d' e' p'
      | none =>
        match findValidCompPairIdx terms degree with
        | some (i, j) =>
          let (t', d', e', p') := buildCancelPairDirect i j terms degree proofExpr vExpr
          go n t' d' e' p'
        | none =>
          match findLikeTermIdx terms with
          | some (i, j) =>
            let (t', d', e', p') := buildMergeTermsDirect i j terms degree proofExpr vExpr
            go n t' d' e' p'
          | none =>
            (⟨terms, degree⟩, constrExpr, proofExpr)
  -- Fuel bound: each cancel-pair step may produce a zero that needs a second step to remove
  -- (2 fuel per pair), plus initial zeros and like-term merges. 4 * length + 1 is a safe bound.
  go (normFuel rawConstr.terms.length) rawConstr.terms rawConstr.degree rawExpr rawProof

-- Pol RPN proof builder

/-- RPN stack element for the metaprogram: constraint data + expr + proof. -/
inductive MetaStackElem where
  | constr : StoredConstr → MetaStackElem
  | nat : Nat → MetaStackElem

/-- Execute pol RPN and build proof terms.
    Each stored proof has type `PBFmla.proof ctx c`. -/
def buildPolProof (ops : List PolOp) (db : Std.HashMap Nat StoredConstr)
    (ctx : Expr) :
    Except String StoredConstr := do
  let execOne (stack : List MetaStackElem) (op : PolOp) :
      Except String (List MetaStackElem) :=
    match op with
    | .pushId id =>
      match db[id]? with
      | some sc => .ok (.constr sc :: stack)
      | none => .error s!"pol: constraint ID {id} not in database"
    | .pushNat n => .ok (.nat n :: stack)
    | .pushLitAxiom lit => do
      let pbLit ← opbLitToPB lit
      let c : Sat.PB.Constr := ⟨[(1, pbLit)], 0⟩
      let cExpr := buildConstrExpr c
      -- Proof: lit_axiom is unconditionally satisfied
      -- PBFmla.proof ctx c = ∀ v, allSat v → c.sat v
      -- = fun v _ => lit_axiom_pos/neg i v
      let vTy := mkConst ``Sat.PB.Valuation
      let allSatTy := mkApp2 (mkConst ``Sat.PB.PBFmla.allSat) (mkBVar 0) ctx
      let axiomProof := match pbLit with
        | .pos i => mkApp2 (mkConst ``Sat.PB.lit_axiom_pos) (mkRawNatLit i) (mkBVar 1)
        | .neg i => mkApp2 (mkConst ``Sat.PB.lit_axiom_neg) (mkRawNatLit i) (mkBVar 1)
      let proof := mkLambda `v .default vTy <|
        mkLambda `_ .default allSatTy axiomProof
      .ok (.constr ⟨c, cExpr, proof⟩ :: stack)
    | .add =>
      match stack with
      | .constr sc2 :: .constr sc1 :: rest =>
        let newConstr := addConstrs sc1.constr sc2.constr
        let newExpr := buildConstrExpr newConstr
        -- Proof: fun v hv => add_sat c1 c2 v (sc1.proof v hv) (sc2.proof v hv)
        let vTy := mkConst ``Sat.PB.Valuation
        let allSatTy := mkApp2 (mkConst ``Sat.PB.PBFmla.allSat) (mkBVar 0) ctx
        let p1 := mkApp2 sc1.proof (mkBVar 1) (mkBVar 0)
        let p2 := mkApp2 sc2.proof (mkBVar 1) (mkBVar 0)
        let addApp := mkApp5 (mkConst ``Sat.PB.add_sat)
          sc1.expr sc2.expr (mkBVar 1) p1 p2
        let proof := mkLambda `v .default vTy <|
          mkLambda `hv .default allSatTy addApp
        .ok (.constr ⟨newConstr, newExpr, proof⟩ :: rest)
      | _ => .error "pol +: need two constraints on stack"
    | .mul =>
      match stack with
      | .nat k :: .constr sc :: rest =>
        -- k=0 is valid: zeroes out the constraint (useful for masking terms)
        let newConstr := mulConstr sc.constr k
        let newExpr := buildConstrExpr newConstr
        -- Proof: fun v hv => mul_sat c k v (sc.proof v hv)
        let vTy := mkConst ``Sat.PB.Valuation
        let allSatTy := mkApp2 (mkConst ``Sat.PB.PBFmla.allSat) (mkBVar 0) ctx
        let p := mkApp2 sc.proof (mkBVar 1) (mkBVar 0)
        let mulApp := mkApp4 (mkConst ``Sat.PB.mul_sat) sc.expr (mkRawNatLit k) (mkBVar 1) p
        let proof := mkLambda `v .default vTy <|
          mkLambda `hv .default allSatTy mulApp
        .ok (.constr ⟨newConstr, newExpr, proof⟩ :: rest)
      | _ => .error "pol *: need integer on top of constraint on stack"
    | .div =>
      match stack with
      | .nat k :: .constr sc :: rest =>
        if k == 0 then .error "pol d: divisor must be positive"
        else
          -- VeriPB normalizes before division (cancel complementary pairs first)
          let (normC, normE, normP) := buildNormalization sc.constr sc.expr sc.proof ctx
          let newConstr := divConstr normC k
          let newExpr := buildConstrExpr newConstr
          -- Proof: fun v hv => div_sat normC k hk v (normP v hv)
          let vTy := mkConst ``Sat.PB.Valuation
          let allSatTy := mkApp2 (mkConst ``Sat.PB.PBFmla.allSat) (mkBVar 0) ctx
          let p := mkApp2 normP (mkBVar 1) (mkBVar 0)
          let hkProof := mkNatLtProof 0 k
          let divApp := mkApp5 (mkConst ``Sat.PB.div_sat)
            normE (mkRawNatLit k) hkProof (mkBVar 1) p
          let proof := mkLambda `v .default vTy <|
            mkLambda `hv .default allSatTy divApp
          .ok (.constr ⟨newConstr, newExpr, proof⟩ :: rest)
      | _ => .error "pol d: need integer on top of constraint on stack"
    | .saturate =>
      match stack with
      | .constr sc :: rest =>
        -- VeriPB normalizes before saturation (cancel complementary pairs first)
        let (normC, normE, normP) := buildNormalization sc.constr sc.expr sc.proof ctx
        let newConstr := saturateConstr normC
        let newExpr := buildConstrExpr newConstr
        -- Proof: fun v hv => saturate_sat normC v (normP v hv)
        let vTy := mkConst ``Sat.PB.Valuation
        let allSatTy := mkApp2 (mkConst ``Sat.PB.PBFmla.allSat) (mkBVar 0) ctx
        let p := mkApp2 normP (mkBVar 1) (mkBVar 0)
        let satApp := mkApp3 (mkConst ``Sat.PB.saturate_sat) normE (mkBVar 1) p
        let proof := mkLambda `v .default vTy <|
          mkLambda `hv .default allSatTy satApp
        .ok (.constr ⟨newConstr, newExpr, proof⟩ :: rest)
      | _ => .error "pol s: need constraint on stack"
    | .weaken varName =>
      match stack with
      | .constr sc :: rest => do
        let varIdx ← if varName.startsWith "x" then
          match (varName.drop 1).toString.toNat? with
          | some n => if n > 0 then pure (n - 1) else .error "variable index must be > 0"
          | none => .error s!"invalid variable in weaken: {varName}"
        else
          .error s!"expected variable name starting with 'x', got: {varName}"
        -- VeriPB weakens the normalized constraint and removes every term of
        -- the variable (absent variable: no-op; coefficient above the degree:
        -- trivial constraint). Same result as `weakenConstr (normalizeConstr c)`.
        let (normC, _normE, normP) := buildNormalization sc.constr sc.expr sc.proof ctx
        let (newConstr, proof) := buildWeakenVar varIdx ctx normC.terms.length normC normP
        .ok (.constr ⟨newConstr, buildConstrExpr newConstr, proof⟩ :: rest)
      | _ => .error "pol w: need constraint on stack"
    | .lowerRhs => .error "unsupported in veripb_proof: pol operation '-'"
    | .divVar => .error "unsupported in veripb_proof: pol operation 'c'"
    | .mir => .error "unsupported in veripb_proof: pol operation 'n'"
    | .mirVar => .error "unsupported in veripb_proof: pol operation 'm'"
  let finalStack ← ops.foldlM (init := ([] : List MetaStackElem)) execOne
  match finalStack with
  | [.constr sc] =>
    -- Normalize at the end of the pol step (not after each intermediate operation)
    let (normC, normE, normP) := buildNormalization sc.constr sc.expr sc.proof ctx
    .ok ⟨normC, normE, normP⟩
  | [.nat _] => .error "pol: stack ends with integer, not constraint"
  | [] => .error "pol: empty stack at end"
  | _ => .error s!"pol: stack has {finalStack.length} elements at end, expected 1"

-- RUP proof builder

/-- Build a RUP proof using conflict-hint-first approach.
    Uses PB unit propagation to find the conflicting hint, starts the
    accumulator from it, then adds remaining hints via multiply-add-normalize.
    Proof structure:
    ```
    fun v hv => Classical.byContradiction fun hn =>
      let acc := conflict_hint_sat  -- start from conflict hint
      let acc := add_sat + normalize (acc, other hints) ...
      absurd accSat (contra_unsat acc v hc)
    ```
    Inside byContradiction body: BVar 0 = hn, BVar 1 = hv, BVar 2 = v -/
def buildRupProof (targetOPB : OPBConstr) (hints : List RupHint)
    (db : Std.HashMap Nat StoredConstr) (ctx : Expr) (numVars : Nat) :
    Except String StoredConstr := do
  -- Convert target to PB
  let targetConstr ← opbConstrToPB targetOPB
  -- Compute the negation at data level
  let negConstr := targetConstr.negate
  -- Verify precondition: degree ≤ coeffSum
  let cs := targetConstr.coeffSum
  if targetConstr.degree > cs then
    throw s!"RUP: target degree {targetConstr.degree} > coeffSum {cs}"
  if hints.isEmpty then
    throw "RUP: no hints provided"
  -- Find the conflicting hint via PB unit propagation
  let lookupConstr (n : Nat) : Option Sat.PB.Constr :=
    db[n]?.map (·.constr)
  let conflictIdx ← findConflictHint negConstr hints lookupConstr numVars
  -- We'll build the proof body inside byContradiction.
  -- Under `fun v hv => Classical.byContradiction fun hn => ...`:
  --   BVar 0 = hn : ¬ targetConstr.sat v
  --   BVar 1 = hv : allSat v ctx
  --   BVar 2 = v  : Valuation
  let vExpr := mkBVar 2       -- v
  let hvExpr := mkBVar 1      -- hv
  let hnExpr := mkBVar 0      -- hn
  -- Build negation proof: negate_sat_of_not_sat C v hd hn
  let targetExpr := buildConstrExpr targetConstr
  let hdProof := mkNatLeProof targetConstr.degree cs
  let negProof := mkApp4 (mkConst ``Sat.PB.negate_sat_of_not_sat)
    targetExpr vExpr hdProof hnExpr
  let negExpr := buildConstrExpr negConstr
  -- Helper to get hint data + expr + proof
  let getHintProof (h : RupHint) : Except String (Sat.PB.Constr × Expr × Expr) :=
    match h with
    | .negC => .ok (negConstr, negExpr, negProof)
    | .id n =>
      match db[n]? with
      | some sc =>
        let satProof := mkApp2 sc.proof vExpr hvExpr
        .ok (sc.constr, sc.expr, satProof)
      | none => .error s!"RUP: hint constraint {n} not in database"
  -- Start accumulator from the conflict hint
  let (initC, initE, initP) ← getHintProof hints[conflictIdx]!
  let initAcc := buildNormDirect initC initE initP vExpr
  -- Process all other hints (skipping conflict hint) via multiply-add-normalize
  let hintsArr := hints.toArray
  let processHint (acc : Sat.PB.Constr × Expr × Expr)
      (idx : Nat) : Except String (Sat.PB.Constr × Expr × Expr) := do
    let (accC, accE, accP) := acc
    if accC.isContra then return acc
    let (hintC, hintE, hintP) ← getHintProof hintsArr[idx]!
    match findCompLitPair accC hintC with
    | some (ca, ch, _) =>
      -- Multiply acc by ch, hint by ca for full cancellation
      let (mAccC, mAccE, mAccP) := if ch == 1 then (accC, accE, accP)
        else
          let mc := mulConstr accC ch
          let me := buildConstrExpr mc
          let mp := mkApp4 (mkConst ``Sat.PB.mul_sat)
            accE (mkRawNatLit ch) vExpr accP
          (mc, me, mp)
      let (mHintC, mHintE, mHintP) := if ca == 1 then (hintC, hintE, hintP)
        else
          let mc := mulConstr hintC ca
          let me := buildConstrExpr mc
          let mp := mkApp4 (mkConst ``Sat.PB.mul_sat)
            hintE (mkRawNatLit ca) vExpr hintP
          (mc, me, mp)
      let addedC := addConstrs mAccC mHintC
      let addedE := buildConstrExpr addedC
      let addedP := mkApp5 (mkConst ``Sat.PB.add_sat)
        mAccE mHintE vExpr mAccP mHintP
      .ok (buildNormDirect addedC addedE addedP vExpr)
    | none =>
      let addedC := addConstrs accC hintC
      let addedE := buildConstrExpr addedC
      let addedP := mkApp5 (mkConst ``Sat.PB.add_sat)
        accE hintE vExpr accP hintP
      .ok (buildNormDirect addedC addedE addedP vExpr)
  -- Build list of hint indices to process (all except conflictIdx)
  let otherIndices := (List.range hints.length).filter (· != conflictIdx)
  let (accC, accE, accP) ← otherIndices.foldlM processHint initAcc
  if !accC.isContra then
    throw s!"RUP: not contradictory after processing hints \
      (coeffSum={accC.coeffSum}, degree={accC.degree}, \
      terms={accC.terms.length})"
  -- Build: absurd accP (contra_unsat accC v hc)
  let hcProof := mkNatLtProof accC.coeffSum accC.degree
  let contraApp := mkApp3 (mkConst ``Sat.PB.contra_unsat) accE vExpr hcProof
  let satType := mkApp2 (mkConst ``Sat.PB.Constr.sat) accE vExpr
  let absurdApp := mkApp4 (mkConst ``absurd [.zero])
    satType (mkConst ``False) accP contraApp
  -- Build: fun v hv => Classical.byContradiction fun hn => absurdApp
  let vExprOuter := mkBVar 1
  let satTargetType := mkApp2 (mkConst ``Sat.PB.Constr.sat)
    targetExpr vExprOuter
  let hnType := mkApp (mkConst ``Not) satTargetType
  let byContraBody := mkLambda `hn .default hnType absurdApp
  let byContraProof := mkApp2 (mkConst ``Classical.byContradiction [])
    satTargetType byContraBody
  -- Normalize targetConstr to get the final result
  let (finalC, finalE, finalP) := buildNormDirect targetConstr targetExpr
    byContraProof vExprOuter
  -- Wrap in fun v hv =>
  let vTy := mkConst ``Sat.PB.Valuation
  let allSatTy := mkApp2 (mkConst ``Sat.PB.PBFmla.allSat) (mkBVar 0) ctx
  let wrappedProof := mkLambda `v .default vTy <|
    mkLambda `hv .default allSatTy finalP
  .ok ⟨finalC, finalE, wrappedProof⟩

-- Main proof builder

/-- Execute inner proof steps, returning the updated DB and next ID.
    Used by both top-level `buildProof` and `buildPbcProof` for subproofs.
    Does NOT handle conclusion steps — caller must handle those. -/
partial def execInnerSteps (db : Std.HashMap Nat StoredConstr)
    (nextId : Nat) (steps : Array ProofStep) (ctx : Expr) (numVars : Nat) :
    Except String (Std.HashMap Nat StoredConstr × Nat) := do
  let mut db := db
  let mut nextId := nextId
  for step in steps do
    match step with
    | .formulaSize _ => pure ()
    | .pol ops =>
      let sc ← match buildPolProof ops db ctx with
        | .ok sc => .ok sc
        | .error e => .error s!"step {nextId}: {e}"
      db := db.insert nextId sc
      nextId := nextId + 1
    | .rup constr hints =>
      let sc ← match buildRupProof constr hints db ctx numVars with
        | .ok sc => .ok sc
        | .error e => .error s!"step {nextId}: {e}"
      db := db.insert nextId sc
      nextId := nextId + 1
    | .pbc constrOPB innerSteps resultId =>
      let (sc, newNextId) ← buildPbcStep constrOPB innerSteps resultId
        db ctx nextId numVars
      db := db.insert newNextId sc
      nextId := newNextId + 1
    | .red _ _ _ =>
      throw "red steps in Expr-building mode not yet supported; use reflection checker"
    | .deld ids =>
      for id in ids do db := db.erase id
    | .delc ids =>
      for id in ids do db := db.erase id
    | .output => pure ()
    | .conclusion _ => pure ()  -- handled by caller
    -- `sol` adds no constraint and its solution does not affect an
    -- unsatisfiability proof, so it is skipped (unchecked)
    | .sol _ _ => pure ()
    -- `soli` adds the objective-improving constraint under a new ID, which
    -- this path cannot build; skipping it would shift every later ID
    | .soli _ _ => throw "unsupported in veripb_proof: soli"
    | .conclusionSat _ => pure ()  -- conclusions handled by caller
    | .conclusionBounds _ _ _ _ => pure ()  -- conclusions handled by caller
    | .ia .. => throw "unsupported in veripb_proof: ia"
    | .delcChecked .. => throw "unsupported in veripb_proof: checked delc"
    | .core .. | .coreRange .. => throw "unsupported in veripb_proof: core"
    | .strengtheningToCore _ =>
      throw "unsupported in veripb_proof: strengthening_to_core"
    | .dom .. | .strengthening .. => throw "unsupported in veripb_proof: dom/red"
    | .proofgoal .. | .scope .. =>
      throw "unsupported in veripb_proof: proofgoal/scope outside red"
    | .defOrder _ | .loadOrder .. =>
      throw "unsupported in veripb_proof: def_order/load_order"
    | .obji _ | .eobj _ | .obju .. =>
      throw "unsupported in veripb_proof: obji/eobj/obju"
    | .outputClaim .. => throw "unsupported in veripb_proof: output claim"
    | .conclusionNone => throw "unsupported in veripb_proof: conclusion NONE"
  return (db, nextId)
where
  /-- Build a pbc subproof step. Returns StoredConstr for the derived
      constraint and the next ID to use after the subproof.
      Strategy: create extended context, lift DB, run inner steps,
      extract contradiction, apply pbc_sound. -/
  buildPbcStep (constrOPB : OPBConstr) (innerSteps : Array ProofStep)
      (resultId : Nat) (db : Std.HashMap Nat StoredConstr) (ctx : Expr)
      (nextIdStart : Nat) (numVars : Nat) :
      Except String (StoredConstr × Nat) := do
    -- Reject conclusion/output steps inside subproofs
    if innerSteps.any (fun s => match s with
        | .conclusion _ | .output => true | _ => false) then
      throw "pbc subproof contains 'conclusion' or 'output' step"
    -- Convert target to PB
    let targetConstr ← opbConstrToPB constrOPB
    let cs := targetConstr.coeffSum
    if targetConstr.degree > cs then
      throw s!"pbc: target degree {targetConstr.degree} > coeffSum {cs}"
    let negConstr := targetConstr.negate
    let targetExpr := buildConstrExpr targetConstr
    let negExpr := buildConstrExpr negConstr
    -- Build ctx_ext = PBFmla.and ctx (PBFmla.one negConstr)
    let oneNeg := mkApp (mkConst ``Sat.PB.PBFmla.one) negExpr
    let ctxExt := mkApp2 (mkConst ``Sat.PB.PBFmla.and) ctx oneNeg
    -- Lift existing DB entries from ctx to ctx_ext
    -- For each sc with proof : ∀ v, allSat v ctx → c.sat v
    -- Build: fun v hv_ext => sc.proof v (allSat_and_left hv_ext)
    let vTy := mkConst ``Sat.PB.Valuation
    let allSatExtTy := mkApp2 (mkConst ``Sat.PB.PBFmla.allSat) (mkBVar 0) ctxExt
    let extractLeft := mkApp4 (mkConst ``Sat.PB.allSat_and_left)
      (mkBVar 1) ctx oneNeg (mkBVar 0)
    let mut subDb : Std.HashMap Nat StoredConstr := {}
    for (id, sc) in db.toList do
      let liftedBody := mkApp2 sc.proof (mkBVar 1) extractLeft
      let liftedProof := mkLambda `v .default vTy <|
        mkLambda `hv .default allSatExtTy liftedBody
      subDb := subDb.insert id { sc with proof := liftedProof }
    -- Add negated constraint via subsumption
    let selfSub := mkApp (mkConst ``Sat.PB.PBFmla.subsumes_self) ctxExt
    let subRight := mkApp4
      (mkConst ``Sat.PB.PBFmla.subsumes_right) ctxExt ctx oneNeg selfSub
    let negProof := mkApp3
      (mkConst ``Sat.PB.PBFmla.proof_of_subsumes) ctxExt negExpr subRight
    let negId := nextIdStart
    subDb := subDb.insert negId
      { constr := negConstr, expr := negExpr, proof := negProof }
    -- Run inner steps in ctx_ext
    let (finalDb, finalNextId) ← execInnerSteps subDb (negId + 1)
      innerSteps ctxExt numVars
    -- Look up the qed result — must be contradictory
    match finalDb[resultId]? with
    | none => throw s!"pbc qed: constraint {resultId} not in database"
    | some sc =>
      if !sc.constr.isContra then
        throw s!"pbc qed: constraint {resultId} is not contradictory \
          (coeffSum={sc.constr.coeffSum}, degree={sc.constr.degree})"
      -- Build the inner contradiction: ∀ v, allSat v ctx_ext → False
      let allSatExtTy := mkApp2 (mkConst ``Sat.PB.PBFmla.allSat) (mkBVar 0) ctxExt
      let satProof := mkApp2 sc.proof (mkBVar 1) (mkBVar 0)
      let hcProof := mkNatLtProof sc.constr.coeffSum sc.constr.degree
      let contraApp := mkApp3
        (mkConst ``Sat.PB.contra_unsat) sc.expr (mkBVar 1) hcProof
      let satType := mkApp2 (mkConst ``Sat.PB.Constr.sat) sc.expr (mkBVar 1)
      let absurdApp := mkApp4 (mkConst ``absurd [.zero])
        satType (mkConst ``False) satProof contraApp
      let innerContra := mkLambda `v .default vTy <|
        mkLambda `hv .default allSatExtTy absurdApp
      -- innerContra : ∀ v, allSat v ctx_ext → False
      -- Transform to: ∀ v, allSat v ctx → C.negate.sat v → False
      -- = fun v hv hneg => innerContra v (allSat_and_intro hv (allSat_one hneg))
      let allSatCtxTy := mkApp2 (mkConst ``Sat.PB.PBFmla.allSat) (mkBVar 0) ctx
      let negSatTy := mkApp2 (mkConst ``Sat.PB.Constr.sat) negExpr (mkBVar 1)
      -- Under fun v hv hneg: BVar 0 = hneg, BVar 1 = hv, BVar 2 = v
      let oneProof := mkApp3 (mkConst ``Sat.PB.allSat_one)
        (mkBVar 2) negExpr (mkBVar 0)
      let introProof := mkApp5 (mkConst ``Sat.PB.allSat_and_intro)
        (mkBVar 2) ctx oneNeg (mkBVar 1) oneProof
      let contraBody := mkApp2 innerContra (mkBVar 2) introProof
      let hBody := mkLambda `v .default vTy <|
        mkLambda `hv .default allSatCtxTy <|
          mkLambda `hneg .default negSatTy contraBody
      -- hBody : ∀ v, allSat v ctx → C.negate.sat v → False
      -- Apply pbc_sound: pbc_sound ctx C hd hBody
      let hdProof := mkNatLeProof targetConstr.degree cs
      let pbcProof := mkApp4 (mkConst ``Sat.PB.pbc_sound)
        ctx targetExpr hdProof hBody
      -- Normalize the target constraint
      let (normC, normE, normP) :=
        buildNormalization targetConstr targetExpr pbcProof ctx
      .ok (⟨normC, normE, normP⟩, finalNextId)

/-- Build the main proof of unsatisfiability.
    Returns a proof of type `∀ v, allSat v ctx → False`. -/
partial def buildProof (constrs : Array Sat.PB.Constr) (ctx ctx' : Expr)
    (steps : Array ProofStep) (numVars : Nat) : Except String Expr := do
  let p := mkApp (mkConst ``Sat.PB.PBFmla.subsumes_self) ctx
  let initDb := (← buildClauses constrs ctx 0 constrs.size ctx' p default).2
  let initNextId := constrs.size + 1
  let (db, _) ← execInnerSteps initDb initNextId steps ctx numVars
  -- Find the conclusion step
  for step in steps do
    match step with
    | .conclusion id =>
      match db[id]? with
      | some sc =>
        if sc.constr.isContra then
          let vTy := mkConst ``Sat.PB.Valuation
          let allSatTy := mkApp2 (mkConst ``Sat.PB.PBFmla.allSat) (mkBVar 0) ctx
          let satProof := mkApp2 sc.proof (mkBVar 1) (mkBVar 0)
          let hcProof := mkNatLtProof sc.constr.coeffSum sc.constr.degree
          let contraApp := mkApp3 (mkConst ``Sat.PB.contra_unsat) sc.expr (mkBVar 1) hcProof
          let satType := mkApp2 (mkConst ``Sat.PB.Constr.sat) sc.expr (mkBVar 1)
          let absurdApp := mkApp4 (mkConst ``absurd [.zero])
            satType (mkConst ``False) satProof contraApp
          let finalProof := mkLambda `v .default vTy <|
            mkLambda `hv .default allSatTy absurdApp
          return finalProof
        else
          throw s!"conclusion constraint {id} is not contradictory"
      | none => throw s!"conclusion constraint {id} not in database"
    | _ => pure ()
  throw "no conclusion step found"

-- Propositional reification (Bool-to-Prop bridge)

/-- Check if an expression is `List.nil`. -/
private def isNilExpr (e : Expr) : Bool :=
  e.isAppOf ``List.nil

/-- Build the reified propositional theorem from the PB unsatisfiability proof.
    Transforms `∀ v : Valuation, allSat v ctx → False` into
    `∀ (a₁ ... aₙ : Prop), (reified negation of formula)`.

    Works under `2*nvars + 1` quantifiers:
    `a₁ .. aₙ : Prop, pv : Nat → Prop, h₁ : pv 0 ↔ a₁, ..., hₙ : pv (n-1) ↔ aₙ`

    Mirrors `buildReify` from Mathlib's `Mathlib/Tactic/Sat/FromLRAT.lean`. -/
partial def buildReify (ctx ctx' proof : Expr) (nvars : Nat) : Except String (Expr × Expr) := do
  let (e, pr) ← reifyFmla ctx'
  -- Build: fun (pv : Nat → Prop) (h₁ : pv 0 ↔ a₁) ... (hₙ : pv (n-1) ↔ aₙ) => pr
  let mut pr := pr
  for i in [0:nvars] do
    let j := nvars - i - 1
    -- hⱼ : pv j ↔ aⱼ
    -- pv is at BVar j (relative to current depth), aⱼ is at BVar nvars (further out)
    let ty := mkApp2 (mkConst ``Iff) (mkApp (mkBVar j) (mkRawNatLit j)) (mkBVar nvars)
    pr := mkLambda `h .default ty pr
  -- pv : Nat → Prop
  let pvType := mkForall `_ .default (mkConst ``Nat) (mkSort .zero)
  pr := mkLambda `v .default pvType pr
  -- Lower `e` out of the pv + h₁..hₙ binders
  let mut e := e.lowerLooseBVars (nvars + 1) (nvars + 1)
  -- Build ps = [a₁, ..., aₙ] : List Prop
  let cons := mkApp (mkConst ``List.cons [.zero]) (mkSort .zero)
  let nil := mkApp (mkConst ``List.nil [.zero]) (mkSort .zero)
  let rec mkPS depth e
    | 0 => e
    | n + 1 => mkPS (depth + 1) (mkApp2 cons (mkBVar depth) e) n
  pr := mkApp5 (mkConst ``Sat.PB.PBFmla.refuteProp) e (mkPS 0 nil nvars) ctx proof pr
  -- Introduce ∀ a₁ ... aₙ : Prop
  for _ in [0:nvars] do
    e := mkForall `a .default (mkSort .zero) e
    pr := mkLambda `a .default (mkSort .zero) pr
  pure (e, pr)
where
  /-- The `pv` variable under the `a₁ ... aₙ, pv, h₁ ... hₙ` context -/
  pv := mkBVar nvars
  /-- Reify a PBFmla expression into a propositional expression. -/
  reifyFmla (f : Expr) : Except String (Expr × Expr) :=
    match f.getAppFn.constName? with
    | some ``Sat.PB.PBFmla.and =>
      let f₁ := f.appFn!.appArg!
      let f₂ := f.appArg!
      do
        let (e₁, h₁) ← reifyFmla f₁
        let (e₂, h₂) ← reifyFmla f₂
        .ok (mkApp2 (mkConst ``Or) e₁ e₂,
         mkApp7 (mkConst ``Sat.PB.PBFmla.Reify_or) pv f₁ e₁ f₂ e₂ h₁ h₂)
    | some ``Sat.PB.PBFmla.one =>
      let c := f.appArg!
      do
        let (e, h) ← reifyConstr c
        .ok (e, mkApp4 (mkConst ``Sat.PB.PBFmla.Reify_one) pv c e h)
    | some name => .error s!"buildReify.reifyFmla: unexpected formula head '{name}'"
    | none => .error "buildReify.reifyFmla: expression has no constant head"
  /-- Reify a constraint expression (walks the term list for CNF constraints). -/
  reifyConstr (c : Expr) : Except String (Expr × Expr) :=
    -- c is `Constr.mk terms degree`
    let terms := c.appFn!.appArg!
    if isNilExpr terms then
      .ok (mkConst ``True, mkApp (mkConst ``Sat.PB.Constr.Reify_cnf_zero) pv)
    else reifyConstr1 terms
  /-- Reify a nonempty constraint term list. -/
  reifyConstr1 (terms : Expr) : Except String (Expr × Expr) :=
    -- terms is `List.cons (Prod.mk coeff lit) rest`
    let pair := terms.appFn!.appArg!  -- (coeff, lit) : Prod Nat Literal
    let l := pair.appArg!              -- the literal
    let rest := terms.appArg!          -- remaining terms
    do
      let (e₁, h₁) ← reifyLiteral l
      if isNilExpr rest then
        .ok (e₁, mkApp4 (mkConst ``Sat.PB.Constr.Reify_cnf_one) pv l e₁ h₁)
      else
        let (e₂, h₂) ← reifyConstr1 rest
        .ok (mkApp2 (mkConst ``And) e₁ e₂,
         mkApp7 (mkConst ``Sat.PB.Constr.Reify_cnf_and) pv l e₁ rest e₂ h₁ h₂)
  /-- Reify a literal expression. -/
  reifyLiteral (l : Expr) : Except String (Expr × Expr) :=
    let n := l.appArg!
    let (e, h) := reifyVar n
    match l.appFn!.constName? with
    | some ``Sat.PB.Literal.pos =>
      .ok (mkApp (mkConst ``Not) e,
       mkApp4 (mkConst ``Sat.PB.Literal.Reify_pos) pv e n h)
    | some ``Sat.PB.Literal.neg =>
      .ok (e, mkApp4 (mkConst ``Sat.PB.Literal.Reify_neg) pv e n h)
    | some name => .error s!"buildReify.reifyLiteral: unexpected literal head '{name}'"
    | none => .error "buildReify.reifyLiteral: expression has no constant head"
  /-- Look up a variable in the quantifier context.
      Under `(a₀ ... a_{n-1} : Prop) (pv) (h₀ : pv 0 ↔ a₀) ... (h_{n-1})`:
      - `aᵢ` is at de Bruijn index `2*nvars - i`
      - `hᵢ` is at de Bruijn index `nvars - i - 1` -/
  reifyVar (v : Expr) : Expr × Expr :=
    let n := v.rawNatLit?.getD 0
    (mkBVar (2 * nvars - n), mkBVar (nvars - n - 1))

-- Top-level entry point

/-- Parse CNF + VeriPB proof and construct a proof of unsatisfiability.
    Returns (numVars, ctx, ctx', proof) where proof : PBFmla.proof ctx [].
    Adds auxiliary declarations to the environment. -/
def fromVeriPBAux (cnf proof : String) (name : Name) :
    MetaM (Nat × Expr × Expr × Expr) := do
  -- Parse CNF
  let formula ← match parseDimacs cnf with
    | .ok f => pure f
    | .error e => throwError "CNF parse error: {e}"
  if formula.clauses.isEmpty then throwError "empty CNF"
  -- Convert to PB constraints
  let pbArray ← formula.clauses.mapM fun clause =>
    match dimacsClauseToPB clause with
    | .ok c => pure c
    | .error e => throwError "clause conversion: {e}"
  -- Build formula expression (balanced tree)
  let ctx' ← match buildConj pbArray 0 pbArray.size with
    | .ok e => pure e
    | .error e => throwError "formula construction: {e}"
  -- Add as a definition for efficient kernel checking
  let ctxName := name ++ `ctx
  addDecl <| Declaration.defnDecl {
    name := ctxName
    levelParams := []
    type := mkConst ``Sat.PB.PBFmla
    value := ctx'
    hints := .regular 0
    safety := .safe
  }
  let ctx := mkConst ctxName
  -- Parse VeriPB proof
  let proofData ← match parseVeriPBProofWith { numVars := formula.numVars } proof with
    | .ok p => pure p
    | .error e => throwError "VeriPB parse error: {e}"
  -- Build the proof
  match buildProof pbArray ctx ctx' proofData.steps formula.numVars with
  | .ok proofExpr =>
    let proofName := name ++ `proof
    -- The proof type: ∀ v, PBFmla.allSat v ctx → False
    let proofType := mkForall `v .default (mkConst ``Sat.PB.Valuation) <|
      mkForall `hv .default (mkApp2 (mkConst ``Sat.PB.PBFmla.allSat) (mkBVar 0) ctx) <|
        mkConst ``False
    addDecl <| Declaration.thmDecl {
      name := proofName
      levelParams := []
      type := proofType
      value := proofExpr
    }
    -- Build reified propositional theorem
    let (reifyType, reifyValue) ←
      match buildReify ctx ctx' (mkConst proofName) formula.numVars with
      | .ok r => pure r
      | .error e => throwError "reification: {e}"
    addDecl <| Declaration.thmDecl {
      name
      levelParams := []
      type := reifyType
      value := reifyValue
    }
    return (formula.numVars, ctx, ctx', mkConst name)
  | .error e => throwError "proof construction failed: {e}"

/-- User-facing command: `veripb_proof name "cnf..." "proof..."` -/
elab "veripb_proof " n:ident ppSpace cnf:str ppSpace proof:str : command => do
  let name := (← getCurrNamespace) ++ n.getId
  liftTermElabM do
    let cnfStr := cnf.getString
    let proofStr := proof.getString
    let (_nvars, _ctx, _ctx', _proof) ← fromVeriPBAux cnfStr proofStr name

/-- Term-level elaborator: `from_veripb "cnf..." "proof..."`.
    Produces the reified propositional theorem directly as a term.
    Usage: `theorem unsat : ... := from_veripb "p cnf ..." "pseudo-Boolean ..."` -/
elab "from_veripb " cnf:str ppSpace proof:str : term <= expectedType => do
  let cnfStr := cnf.getString
  let proofStr := proof.getString
  -- Use a fresh hygienic name for auxiliary declarations
  let name ← Lean.Elab.Term.mkAuxName `_veripb
  let (_nvars, _ctx, _ctx', proofConst) ← fromVeriPBAux cnfStr proofStr name
  -- Check that the produced type matches the expected type
  let proofType ← inferType proofConst
  unless (← isDefEq proofType expectedType) do
    throwError "from_veripb: proof type{indentExpr proofType}\n\
      does not match expected type{indentExpr expectedType}"
  return proofConst

/-- Command with file loading:
`veripb_proof_file name "path/to/cnf" "path/to/proof"`.
Reads CNF and proof files from disk at elaboration time. -/
elab "veripb_proof_file " n:ident ppSpace cnfPath:str ppSpace proofPath:str : command => do
  let name := (← getCurrNamespace) ++ n.getId
  liftTermElabM do
    let cnfFile := System.FilePath.mk cnfPath.getString
    let proofFile := System.FilePath.mk proofPath.getString
    let cnfStr ← IO.FS.readFile cnfFile
    let proofStr ← IO.FS.readFile proofFile
    let (_nvars, _ctx, _ctx', _proof) ← fromVeriPBAux cnfStr proofStr name

/-- Term-level elaborator with file loading:
`from_veripb_file "path/to/cnf" "path/to/proof"`.
Reads CNF and proof files from disk at elaboration time. -/
elab "from_veripb_file " cnfPath:str ppSpace proofPath:str : term <= expectedType => do
  let cnfFile := System.FilePath.mk cnfPath.getString
  let proofFile := System.FilePath.mk proofPath.getString
  let cnfStr ← IO.FS.readFile cnfFile
  let proofStr ← IO.FS.readFile proofFile
  let name ← Lean.Elab.Term.mkAuxName `_veripb
  let (_nvars, _ctx, _ctx', proofConst) ← fromVeriPBAux cnfStr proofStr name
  let proofType ← inferType proofConst
  unless (← isDefEq proofType expectedType) do
    throwError "from_veripb_file: proof type\
      {indentExpr proofType}\n\
      does not match expected type{indentExpr expectedType}"
  return proofConst

-- Direct PB constraint entry point (no CNF parsing)

/-- Verify a VeriPB proof against PB constraints given directly.
    Returns (ctx, ctx', proofExpr) where proofExpr : ∀ v, allSat v ctx → False.
    Skips CNF parsing and reification — caller provides the constraints.
    Adds auxiliary declarations to the environment. -/
def fromVeriPBDirect (constrs : Array Sat.PB.Constr) (numVars : Nat)
    (proofStr : String) (name : Name) (vt : VarTable := {}) :
    MetaM (Expr × Expr × Expr) := do
  if constrs.isEmpty then throwError "empty constraint array"
  -- Build formula expression (balanced tree)
  let ctx' ← match buildConj constrs 0 constrs.size with
    | .ok e => pure e
    | .error e => throwError "formula construction: {e}"
  -- Add as a definition for efficient kernel checking
  let ctxName := name ++ `ctx
  addDecl <| Declaration.defnDecl {
    name := ctxName
    levelParams := []
    type := mkConst ``Sat.PB.PBFmla
    value := ctx'
    hints := .regular 0
    safety := .safe
  }
  let ctx := mkConst ctxName
  -- Parse VeriPB proof
  let proofData ← match parseVeriPBProofWith
      { vt with numVars := max vt.numVars numVars } proofStr with
    | .ok p => pure p
    | .error e => throwError "VeriPB parse error: {e}"
  -- Build the proof
  match buildProof constrs ctx ctx' proofData.steps numVars with
  | .ok proofExpr =>
    let proofName := name ++ `proof
    let proofType := mkForall `v .default (mkConst ``Sat.PB.Valuation) <|
      mkForall `hv .default
        (mkApp2 (mkConst ``Sat.PB.PBFmla.allSat) (mkBVar 0) ctx) <|
        mkConst ``False
    addDecl <| Declaration.thmDecl {
      name := proofName
      levelParams := []
      type := proofType
      value := proofExpr
    }
    return (ctx, ctx', mkConst proofName)
  | .error e => throwError "proof construction failed: {e}"


-- OPB file parsing for native PB instances

/-- An OPB objective in minimization form with nonnegative coefficients:
`f = Σ coeff·lit + offset`. A `max:` objective is negated first, as VeriPB
does (`PBObjective::from_terms` with `is_maximization`), and a negative
coefficient `-a·l` becomes `a·¬l` with `-a` added to the offset. -/
structure OPBObjective where
  terms : List Sat.PB.Term
  offset : Int
  /-- The file had `max:` (the objective above is the negated one). -/
  fromMax : Bool := false
  deriving Repr

/-- A parsed OPB file. `names` lists the variables not written `x<N>` with
their indices. -/
structure OPBInstance where
  numVars : Nat
  constrs : Array Sat.PB.Constr
  objective : Option OPBObjective
  names : List (String × Nat)
  deriving Repr

/-- The objective terms the commands pass to the checker: those of the
normalized objective, or `[]`. -/
def OPBInstance.objTerms (I : OPBInstance) : List Sat.PB.Term :=
  match I.objective with
  | some o => o.terms
  | none => []

/-- The objective offset the commands pass to the checker: that of the
normalized objective, or `0`. -/
def OPBInstance.objOffset (I : OPBInstance) : Int :=
  match I.objective with
  | some o => o.offset
  | none => 0

/-! #### Reference OPB parser (string based, not used at runtime) -/

/-- End-of-line marker in the OPB token stream. -/
private def opbEOL : String := "\n"

/-- Tokens of an OPB file: whitespace-separated, `;` on its own, a leading
relation (`>=`, `<=`, `=`) split off its number, `*` lines skipped, and
`opbEOL` after the tokens of every nonempty line (VeriPB reads one statement
per line). -/
private def opbTokens (s : String) : Array String := Id.run do
  let mut toks : Array String := #[]
  for line in s.splitOn "\n" do
    let t := line.trimAscii.toString
    if t.isEmpty || t.startsWith "*" then continue
    for w in ((t.replace ";" " ; ").replace "\t" " ").splitOn " " do
      let w := w.trimAscii.toString
      if w.isEmpty then continue
      let rel := if w.startsWith ">=" then ">=" else if w.startsWith "<=" then "<="
        else if w.startsWith "=" then "=" else ""
      if !rel.isEmpty && w.length > rel.length then
        toks := toks.push rel
        toks := toks.push (w.drop rel.length).toString
      else
        toks := toks.push w
    toks := toks.push opbEOL
  return toks

/-- Byte `b` may occur after the first character of an OPB variable
(`[_a-zA-Z0-9\-^\[\]{}]`). -/
@[inline] def opbVarByte (b : UInt8) : Bool :=
  (b ≥ 97 && b ≤ 122) || (b ≥ 65 && b ≤ 90) || (b ≥ 48 && b ≤ 57) ||
  b == 95 || b == 45 || b == 94 || b == 91 || b == 93 || b == 123 || b == 125

/-- `s` without its first `k` bytes is an OPB variable: VeriPB's `Var`
token `[a-zA-Z_][_a-zA-Z0-9\-^\[\]{}]+` (`opb_token.rs`), except `x`
followed by digits with a leading `0` (`x0`, `x01`; see
`OPBSpec.isZeroXName`). -/
private def opbVarAt (s : String) (k : Nat) : Bool := Id.run do
  let n := s.utf8ByteSize
  if k + 2 > n then return false
  let b := byteAt s k
  if !((b ≥ 97 && b ≤ 122) || (b ≥ 65 && b ≤ 90) || b == 95) then return false
  let mut zeroX := b == 120 && byteAt s (k + 1) == 48
  for i in [k + 1:n] do
    let c := byteAt s i
    if !opbVarByte c then return false
    if c < 48 || c > 57 then zeroX := false
  return !zeroX

/-- Is an OPB token a literal (`name` or `~name`)? -/
private def opbIsLit (w : String) : Bool :=
  -- 126 = '~'
  opbVarAt w (if byteAt w 0 == 126 then 1 else 0)

/-- Is an OPB token a label `@[a-zA-Z0-9_^\[\]{}]+` (`opb_token.rs`)? -/
private def opbIsLabel (w : String) : Bool := Id.run do
  let n := w.utf8ByteSize
  -- 64 = '@'
  if n < 2 || byteAt w 0 != 64 then return false
  for i in [1:n] do
    let b := byteAt w i
    if !(opbVarByte b && b != 45) then return false
  return true

/-- Normalize `Σ cᵢ·lᵢ` (integer coefficients) to nonnegative coefficients;
returns the terms and the sum of the negative coefficients. -/
private def normIntTerms (terms : List (Int × Sat.PB.Literal)) :
    List Sat.PB.Term × Int :=
  let (ts, adj) := terms.foldl (init := (([] : List Sat.PB.Term), (0 : Int)))
    fun (acc, adj) (c, l) =>
      if c ≥ 0 then ((c.toNat, l) :: acc, adj)
      else (((-c).toNat, l.negate) :: acc, adj + c)
  (ts.reverse, adj)

/-- Reference OPB parser: the string-based implementation that
`parseOPBNamed` replaced (token array from `opbTokens`, two passes). Not used
at runtime; the differential tests (`Tests/OPBParse.lean`,
`applications/difftest_opb.lean`) compare `parseOPBNamed` against it. Same
language as `parseOPBNamed`. -/
def parseOPBNamedRef (s : String) : Except String OPBInstance := do
  let toks := opbTokens s
  -- Pass 1: largest x<N> index, then named variables in order of appearance.
  let mut maxX := 0
  for w in toks do
    if opbIsLit w then
      let v := if w.startsWith "~" then (w.drop 1).toString else w
      if let some i := canonXIndex? v then maxX := max maxX (i + 1)
  let mut names : Std.HashMap String Nat := {}
  let mut order : Array (String × Nat) := #[]
  let mut nv := maxX
  for w in toks do
    if opbIsLit w then
      let v := if w.startsWith "~" then (w.drop 1).toString else w
      if (canonXIndex? v).isNone && !names.contains v then
        names := names.insert v nv
        order := order.push (v, nv)
        nv := nv + 1
  let lit (w : String) : Except String Sat.PB.Literal := do
    if w == opbEOL then throw "OPB parse: statement ends before ';'"
    if !opbIsLit w then throw s!"OPB parse: expected a literal, got '{w}'"
    let (neg, v) := if w.startsWith "~" then (true, (w.drop 1).toString) else (false, w)
    let i ← match canonXIndex? v with
      | some i => pure i
      | none => match names[v]? with
        | some i => pure i
        | none => throw s!"OPB parse: bad var '{w}'"
    return if neg then .neg i else .pos i
  let int (w : String) : Except String Int :=
    if w == opbEOL then .error "OPB parse: statement ends before ';'"
    else match parseCoeffInt w with
    | .ok c => .ok c
    | .error _ => .error s!"OPB parse: bad coeff '{w}'"
  -- a statement ends with `;` and the end of its line
  let endStmt (pos : Nat) : Except String Unit := do
    let t := toks.getD pos opbEOL
    if t != ";" then
      throw s!"OPB parse: expected ';', got '{if t == opbEOL then "end of line" else t}'"
    if toks.getD (pos + 1) opbEOL != opbEOL then
      throw s!"OPB parse: more than one statement on a line \
        (unexpected '{toks.getD (pos + 1) ""}' after ';')"
  -- Pass 2: statements, one per line.
  let mut pos := 0
  let mut constrs : Array Sat.PB.Constr := #[]
  let mut objective : Option OPBObjective := none
  let n := toks.size
  while pos < n do
    let w := toks[pos]!
    if w == "min:" || w == "max:" then
      if objective.isSome || !constrs.isEmpty then
        throw "OPB parse: an objective must be the first statement and occur only once"
      let isMax := w == "max:"
      pos := pos + 1
      let mut terms : List (Int × Sat.PB.Literal) := []
      let mut constant : Int := 0
      while toks.getD pos ";" != ";" do
        let c ← int toks[pos]!
        pos := pos + 1
        let t := toks.getD pos ";"
        if t == ";" then constant := c
        else
          terms := (c, ← lit t) :: terms
          pos := pos + 1
      endStmt pos
      pos := pos + 2
      let sgn : Int := if isMax then -1 else 1
      let (ts, adj) := normIntTerms (terms.reverse.map fun (c, l) => (sgn * c, l))
      objective := some { terms := ts, offset := sgn * constant + adj, fromMax := isMax }
    else
      if w.startsWith "@" then
        if !opbIsLabel w then throw s!"OPB parse: bad label '{w}'"
        pos := pos + 1
      let mut terms : List (Int × Sat.PB.Literal) := []
      while !([">=", "<=", "="].contains (toks.getD pos ">=")) do
        let c ← int toks[pos]!
        let l ← lit (toks.getD (pos + 1) "")
        terms := (c, l) :: terms
        pos := pos + 2
      let rel := toks.getD pos ""
      let d ← int (toks.getD (pos + 1) "")
      endStmt (pos + 2)
      pos := pos + 4
      let fwd := terms.reverse
      let geq : Sat.PB.Constr :=
        let (ts, adj) := normIntTerms fwd
        ⟨ts, (d - adj).toNat⟩
      let leq : Sat.PB.Constr :=
        let (ts, adj) := normIntTerms (fwd.map fun (c, l) => (-c, l))
        ⟨ts, (-d - adj).toNat⟩
      if rel == ">=" then constrs := constrs.push geq
      else if rel == "<=" then constrs := constrs.push leq
      else constrs := (constrs.push geq).push leq
  return { numVars := nv, constrs, objective, names := order.toList }

/-! #### Byte-level OPB parser

`parseOPBNamed` reads the file once over its UTF-8 bytes (`byteAt`), without
a list of lines, per-line copies, per-token strings or a token array; it
builds the term lists of the constraints directly. All functions are total
(recursion on the remaining byte count). The language is that of VeriPB's
`opb_parser.rs` as `parseOPBNamedRef` reads it:

* Lines are separated by LF. A line whose bytes are all space, tab or CR is
  blank; a line whose first byte other than space, tab and CR is `*` is a
  comment. Both are skipped. Every other line holds exactly one statement.
* Within a statement line, a piece is a maximal run of bytes other than
  space, tab, `;` and LF; `;` is a token of its own. CRs at either end of a
  piece are dropped (a piece of CRs only is no token), a CR inside a piece
  makes it invalid. A piece that starts with `>=`, `<=` or `=` and is longer
  is the relation followed by the rest of the piece as the next token.
* Statements, followed only by spaces, tabs and CRs up to the end of the line:

      stmt  ::= ("min:" | "max:") (INT LIT)* [INT] ";"
              | [LABEL] (INT LIT)* REL INT ";"
      INT   ::= [+-]?[0-9]+
      LIT   ::= "~"? VAR        VAR   ::= [a-zA-Z_][_a-zA-Z0-9\-^\[\]{}]+
      LABEL ::= "@"[a-zA-Z0-9_^\[\]{}]+      REL ::= ">=" | "<=" | "="

  A trailing INT of an objective is its constant. A VAR of the form `x`
  followed by digits with a leading `0` (`x0`, `x01`) is rejected. At most
  one objective, and only as the first statement.

`PBCatcher/OPBSpecCore.lean` states this language declaratively (the trusted
specification), and `PBCatcher/OPBRefine.lean` proves that `parseOPBNamed`
computes it (`parseOPBNamed_toOption`).

`x<N>` (`N ≥ 1` without leading zeros) is index `N-1`; every other variable
name gets an index above the largest `x<N>` index, in order of first
appearance. Since that largest index is known only at the end, a file that
mixes named variables with `x<N>` is parsed a second time with the then known
base index. -/

namespace OPB

/-- A token of an OPB statement line; positions are byte offsets. -/
inductive Tok where
  /-- End of the line: the LF at `pos`, or the end of the input (`pos = n`). -/
  | eol (pos : Nat)
  /-- `;`; the next token starts at `next`. -/
  | semi (next : Nat)
  /-- A piece `[a, e)` (CRs at its ends dropped); the next token starts at `next`. -/
  | word (a e next : Nat)
  /-- A piece that starts with a relation (`0`: `>=`, `1`: `<=`, `2`: `=`),
  the rest `[ra, e)` of the piece (empty if the piece is the relation), and
  the start `next` of the token after the piece. -/
  | rel (k ra e next : Nat)

/-- The first position `≥ i` whose byte is not a space, tab or CR (or the end). -/
def skipWs (s : String) (i : Nat) : Nat :=
  if h : i < s.utf8ByteSize then
    let b := byteAt s i
    if b == 32 || b == 9 || b == 13 then skipWs s (i + 1) else i
  else i
termination_by s.utf8ByteSize - i

/-- The end of the piece at `i`: the first position `≥ i` whose byte is a
space, tab, `;` or LF (or the end). -/
def pieceEnd (s : String) (i : Nat) : Nat :=
  if h : i < s.utf8ByteSize then
    let b := byteAt s i
    if b == 32 || b == 9 || b == 59 || b == 10 then i else pieceEnd s (i + 1)
  else i
termination_by s.utf8ByteSize - i

/-- The first position `≥ i` whose byte is LF (or the end). -/
def lineEnd (s : String) (i : Nat) : Nat :=
  if h : i < s.utf8ByteSize then
    if byteAt s i == 10 then i else lineEnd s (i + 1)
  else i
termination_by s.utf8ByteSize - i

/-- `e` moved left past the CRs that end `[a, e)`. -/
def trimCR (s : String) (a e : Nat) : Nat :=
  if h : a < e then
    if byteAt s (e - 1) == 13 then trimCR s a (e - 1) else e
  else e
termination_by e - a

/-- The token at `i` (after spaces, tabs and CRs). -/
def readTok (s : String) (i : Nat) : Tok :=
  let i := skipWs s i
  if i < s.utf8ByteSize then
    let b := byteAt s i
    if b == 10 then .eol i
    else if b == 59 then .semi (i + 1)
    else
      -- byte `i` is neither a separator nor a CR, so `e > i`
      let j := pieceEnd s (i + 1)
      let e := trimCR s i j
      -- 62 = '>', 60 = '<', 61 = '='
      if (b == 62 || b == 60) && i + 1 < e && byteAt s (i + 1) == 61 then
        .rel (if b == 62 then 0 else 1) (i + 2) e j
      else if b == 61 then .rel 2 (i + 1) e j
      else .word i e j
  else .eol i

/-- Every byte of `[i, e)` is a decimal digit. -/
def allDigits (s : String) (i e : Nat) : Bool :=
  if h : i < e then
    let b := byteAt s i
    b ≥ 48 && b ≤ 57 && allDigits s (i + 1) e
  else true
termination_by e - i

/-- The decimal value of the digits `[i, e)` after `acc`. -/
def digitsVal (s : String) (i e acc : Nat) : Nat :=
  if h : i < e then digitsVal s (i + 1) e (acc * 10 + (byteAt s i - 48).toNat)
  else acc
termination_by e - i

/-- Start of the digits of `[a, e)` after an optional sign (43 = `+`, 45 = `-`). -/
@[inline] def digitsStart (s : String) (a : Nat) : Nat :=
  let b := byteAt s a
  if b == 45 || b == 43 then a + 1 else a

/-- `[a, e)` is an integer `[+-]?[0-9]+`. -/
@[inline] def isInt (s : String) (a e : Nat) : Bool :=
  let k := digitsStart s a
  k < e && allDigits s k e

/-- `[a, e)` starts with `-` (sign of an integer token). -/
@[inline] def isNeg (s : String) (a : Nat) : Bool := byteAt s a == 45

/-- The value of the integer token `[a, e)` (`isInt s a e`). -/
@[inline] def intVal (s : String) (a e : Nat) : Int :=
  let v := digitsVal s (digitsStart s a) e 0
  if isNeg s a then -(v : Int) else v

/-- Every byte of `[i, e)` may occur after the first byte of a variable. -/
def allVarBytes (s : String) (i e : Nat) : Bool :=
  if h : i < e then opbVarByte (byteAt s i) && allVarBytes s (i + 1) e
  else true
termination_by e - i

/-- `[k, e)` is `x` followed by decimal digits with a leading `0` (`x0`,
`x01`, ...: not a variable name, see `OPBSpec.isZeroXName`; 120 = `x`,
48 = `0`). -/
@[inline] def isZeroX (s : String) (k e : Nat) : Bool :=
  byteAt s (k + 1) == 48 && byteAt s k == 120 && allDigits s (k + 2) e

/-- `[k, e)` is an OPB variable (VeriPB's `Var` token
`[a-zA-Z_][_a-zA-Z0-9\-^\[\]{}]+`, except `isZeroX`). -/
@[inline] def isVar (s : String) (k e : Nat) : Bool :=
  let b := byteAt s k
  k + 2 ≤ e && ((b ≥ 97 && b ≤ 122) || (b ≥ 65 && b ≤ 90) || b == 95) &&
    allVarBytes s (k + 1) e && !isZeroX s k e

/-- The variable `[k, e)` is `x<N>` with `N ≥ 1` in decimal without leading
zeros (120 = `x`, 49..57 = `1`..`9`). -/
@[inline] def isXVar (s : String) (k e : Nat) : Bool :=
  let b := byteAt s (k + 1)
  byteAt s k == 120 && b ≥ 49 && b ≤ 57 && allDigits s (k + 2) e

/-- Every byte of `[i, e)` may occur in a label after `@`. -/
def allLabelBytes (s : String) (i e : Nat) : Bool :=
  if h : i < e then
    let b := byteAt s i
    opbVarByte b && b != 45 && allLabelBytes s (i + 1) e
  else true
termination_by e - i

/-- `[a, e)` is a label `@[a-zA-Z0-9_^\[\]{}]+` (64 = `@`). -/
@[inline] def isLabel (s : String) (a e : Nat) : Bool :=
  a + 2 ≤ e && byteAt s a == 64 && allLabelBytes s (a + 1) e

/-- `[a, e)` is `min:` (`some false`), `max:` (`some true`) or neither. -/
def minMax? (s : String) (a e : Nat) : Option Bool :=
  -- 109 = 'm', 105 = 'i', 110 = 'n', 97 = 'a', 120 = 'x', 58 = ':'
  if e == a + 4 && byteAt s a == 109 && byteAt s (a + 3) == 58 then
    let b1 := byteAt s (a + 1)
    let b2 := byteAt s (a + 2)
    if b1 == 105 && b2 == 110 then some false
    else if b1 == 97 && b2 == 120 then some true
    else none
  else none

/-- The text of `[a, e)`, for error messages. -/
def text (s : String) (a e : Nat) : String :=
  String.Pos.Raw.extract s ⟨a⟩ ⟨e⟩

/-- Parser state between statements: the constraints so far, the objective,
the named variables (`names`, and `order` in order of first appearance), and
one above the largest `x<N>` index seen, and the term cache `tc`
(`termCache`). The statement functions take it apart first and pass the
fields separately, so that the arrays and the map stay unshared and are
updated in place. -/
structure St where
  constrs : Array Sat.PB.Constr := #[]
  objective : Option OPBObjective := none
  names : Std.HashMap String Nat := {}
  order : Array (String × Nat) := #[]
  maxX : Nat := 0
  tc : Array Sat.PB.Term := #[]

/-! The term cache: entry `2v` is the term `(1, .pos v)`, entry `2v+1` is
`(1, .neg v)`, both filled when variable `v` is first met (and `2v+1` is
below a cap); unfilled entries are `noTerm`. Every term of the parse result
with coefficient 1 and a cached variable is the cached object, every other
term with a cached variable shares the cached literal, so the lists of all
constraints share these objects. This changes only the memory layout of the
result, not its value. -/

/-- Unfilled entry of the term cache (a filled entry has coefficient 1). -/
def noTerm : Sat.PB.Term := (0, .pos 0)

/-- The term cache with the entries of variable `v` filled, if `2v+1 < cap`
(the cache grows by doubling up to `cap`). -/
def fillCache (tc : Array Sat.PB.Term) (v cap : Nat) : Array Sat.PB.Term :=
  if 2 * v + 1 < cap then
    let tc := if 2 * v + 1 < tc.size then tc
      else tc ++ Array.replicate (max (2 * v + 2) (min cap (2 * tc.size)) - tc.size) noTerm
    (tc.set! (2 * v) (1, .pos v)).set! (2 * v + 1) (1, .neg v)
  else tc

/-- The term `c·l` where `l` has variable `v` and is negated iff `negLit`,
from the cache `tc` (whose entries for `v` are filled, if `v` is below the
cap). -/
@[inline] def mkTerm (tc : Array Sat.PB.Term) (c v : Nat) (negLit : Bool) :
    Sat.PB.Term :=
  let t := tc.getD (2 * v + (if negLit then 1 else 0)) noTerm
  if t.1 == 1 then (if c == 1 then t else (c, t.2))
  else (c, if negLit then .neg v else .pos v)

/-- A `≥`-form term list (reversed) in `≤` form, in order: the literal of
every term with a nonzero coefficient negated. For the original integer
coefficient `c`, the `≥` form of `c·l` is `c·l` (`c ≥ 0`) or `(-c)·¬l`, the
`≤` form is `(-c)·l` (`c ≤ 0`) or `c·¬l`; the two agree for `c = 0`. -/
def revFlip (tc : Array Sat.PB.Term) :
    List Sat.PB.Term → List Sat.PB.Term → List Sat.PB.Term
  | [], out => out
  | t :: rest, out =>
    revFlip tc rest <| (if t.1 == 0 then t else
      match t.2 with
      | .pos v => mkTerm tc t.1 v true
      | .neg v => mkTerm tc t.1 v false) :: out

/-- Relation names, for error messages. -/
def relName (k : Nat) : String :=
  if k == 0 then ">=" else if k == 1 then "<=" else "="

/-- Description of an unexpected token, for error messages. -/
def tokDesc (s : String) : Tok → String
  | .eol _ => "end of line (statement ends before ';')"
  | .semi _ => "';'"
  | .word a e _ => s!"'{text s a e}'"
  | .rel k ra e _ => s!"'{relName k}{text s ra e}'"

/-- `;` at `i` followed by the end of the line; returns the position of the
LF (or the end of the input). -/
def endStmt (s : String) (i : Nat) : Except String Nat :=
  match readTok s i with
  | .semi j =>
    match readTok s j with
    | .eol p => .ok p
    | t => .error s!"more than one statement on a line ({tokDesc s t} after ';')"
  | t => .error s!"expected ';', got {tokDesc s t}"

/-- The `≥`-form term of the integer coefficient `±c` (`neg`: negative) and
the literal with variable `v`, negated iff `negLit`: `c·l` for a coefficient
`≥ 0`, `c·¬l` for a negative one; built with the term cache, after filling
the entries of `v`. Returns the term and the cache. -/
@[inline] def geTerm (tc : Array Sat.PB.Term) (cap : Nat) (neg : Bool) (c : Nat)
    (negLit : Bool) (v : Nat) : Sat.PB.Term × Array Sat.PB.Term :=
  let tc := if (tc.getD (2 * v) noTerm).1 == 1 then tc else fillCache tc v cap
  (mkTerm tc c v (negLit != (neg && c != 0)), tc)

/-- Terms `(INT LIT)*` of a statement from `i`, then its end: for a
constraint (`obj = none`) the relation, the right-hand side and `;`; for an
objective (`obj = some isMax`) an optional constant and `;`. `acc` holds the
`≥`-form terms read so far, reversed; `nsum` and `psum` are the sums of the
absolute values of the negative and of the positive coefficients. Named
variables get the index `base +` their position in `order`. Returns the
position of the LF that ends the line and the new state. -/
def terms (s : String) (base cap : Nat) (obj : Option Bool) (i : Nat)
    (acc : List Sat.PB.Term) (nsum psum : Nat)
    (cs : Array Sat.PB.Constr) (objective : Option OPBObjective)
    (names : Std.HashMap String Nat) (order : Array (String × Nat)) (maxX : Nat)
    (tc : Array Sat.PB.Term) :
    Except String (Nat × St) :=
  let finishObj (isMax : Bool) (constant : Int) (semiPos : Nat) :
      Except String (Nat × St) :=
    match endStmt s semiPos with
    | .error msg => .error msg
    | .ok p =>
      let o : OPBObjective :=
        if isMax then { terms := revFlip tc acc [], offset := -constant - psum, fromMax := true }
        else { terms := acc.reverse, offset := constant - nsum, fromMax := false }
      .ok (p, { constrs := cs, objective := some o, names, order, maxX, tc })
  match readTok s i with
  | .word a e j =>
    if !isInt s a e then .error s!"bad coefficient {tokDesc s (.word a e j)}" else
    let neg := isNeg s a
    let c := digitsVal s (digitsStart s a) e 0
    match readTok s j with
    | .word a2 e2 j2 =>
      -- 126 = '~'
      let negLit := byteAt s a2 == 126
      let k := if negLit then a2 + 1 else a2
      if !isVar s k e2 then .error s!"expected a literal, got '{text s a2 e2}'" else
      let nsum := if neg && c != 0 then nsum + c else nsum
      let psum := if neg && c != 0 then psum else psum + c
      if _h : i < j2 ∧ j2 ≤ s.utf8ByteSize then
        if isXVar s k e2 then
          let v := digitsVal s (k + 1) e2 0 - 1
          let (t, tc) := geTerm tc cap neg c negLit v
          terms s base cap obj j2 (t :: acc) nsum psum cs objective
            names order (max maxX (v + 1)) tc
        else
          let name := text s k e2
          match names[name]? with
          | some v =>
            let (t, tc) := geTerm tc cap neg c negLit v
            terms s base cap obj j2 (t :: acc) nsum psum cs objective names order maxX tc
          | none =>
            let v := base + order.size
            let (t, tc) := geTerm tc cap neg c negLit v
            terms s base cap obj j2 (t :: acc) nsum psum cs objective
              (names.insert name v) (order.push (name, v)) maxX tc
      else .error "internal error: no progress"
    | .semi _ =>
      match obj with
      | some isMax => finishObj isMax (intVal s a e) j
      | none => .error "expected a literal, got ';'"
    | t => .error s!"expected a literal, got {tokDesc s t}"
  | .semi _ =>
    match obj with
    | some isMax => finishObj isMax 0 i
    | none => .error "bad coefficient ';'"
  | .rel k ra e j =>
    match obj with
    | some _ => .error s!"bad coefficient {tokDesc s (.rel k ra e j)}"
    | none =>
      -- the right-hand side: the rest of the relation's piece, or the next token
      let rhs : Except String (Nat × Nat × Nat) :=
        if ra < e then .ok (ra, e, j)
        else match readTok s j with
          | .word a e j => .ok (a, e, j)
          | t => .error s!"bad right-hand side {tokDesc s t}"
      match rhs with
      | .error msg => .error msg
      | .ok (a, e, j) =>
        if !isInt s a e then .error s!"bad right-hand side '{text s a e}'" else
        let d := intVal s a e
        match endStmt s j with
        | .error msg => .error msg
        | .ok p =>
          let cs :=
            if k == 0 then cs.push ⟨acc.reverse, (d + nsum).toNat⟩
            else
              let leq : Sat.PB.Constr := ⟨revFlip tc acc [], (psum - d).toNat⟩
              if k == 1 then cs.push leq
              else (cs.push ⟨acc.reverse, (d + nsum).toNat⟩).push leq
          .ok (p, { constrs := cs, objective, names, order, maxX, tc })
  | .eol _ => .error "statement ends before ';'"
termination_by s.utf8ByteSize - i

/-- The statement starting at `i` (the first byte of its line that is not
a space, tab or CR); returns the position of the LF that ends its line. -/
def stmt (s : String) (base cap i : Nat) (st : St) : Except String (Nat × St) :=
  match st with
  | { constrs, objective, names, order, maxX, tc } =>
    match readTok s i with
    | .word a e j =>
      match minMax? s a e with
      | some isMax =>
        -- every constraint adds at least one entry to `constrs`
        if constrs.isEmpty && objective.isNone then
          terms s base cap (some isMax) j [] 0 0 constrs objective names order maxX tc
        else .error "an objective must be the first statement and occur only once"
      | none =>
        -- 64 = '@'
        if byteAt s a == 64 then
          if isLabel s a e then
            terms s base cap none j [] 0 0 constrs objective names order maxX tc
          else .error s!"bad label '{text s a e}'"
        else terms s base cap none i [] 0 0 constrs objective names order maxX tc
    | _ => terms s base cap none i [] 0 0 constrs objective names order maxX tc

/-- Parse the lines from `i` (a line start; `line` is its 1-based number). -/
def lines (s : String) (base cap i line : Nat) (st : St) : Except String St :=
  if _h : i < s.utf8ByteSize then
    let j := skipWs s i
    -- 10 = LF, 42 = '*'
    let b := byteAt s j
    if j ≥ s.utf8ByteSize then .ok st
    else if b == 10 then
      if h2 : i < j + 1 then lines s base cap (j + 1) (line + 1) st
      else .error "internal error: no progress"
    else if b == 42 then
      let p := lineEnd s j
      if h2 : i < p + 1 then lines s base cap (p + 1) (line + 1) st
      else .error "internal error: no progress"
    else
      match stmt s base cap j st with
      | .error msg => .error s!"OPB parse: line {line}: {msg}"
      | .ok (p, st) =>
        if h2 : i < p + 1 then lines s base cap (p + 1) (line + 1) st
        else .error "internal error: no progress"
  else .ok st
termination_by s.utf8ByteSize - i
decreasing_by all_goals (simp_wf; (try simp (config := { zetaDelta := true }) only at h2); omega)

/-- Parse an OPB file with named variables numbered from `base`. The term
cache covers the variables below `min 2^24 (n/4 + 1)` for a file of `n`
bytes, so its array has at most `n/2 + 2` entries. -/
protected def parseWith (s : String) (base : Nat) : Except String St :=
  lines s base (min (2 ^ 25) (s.utf8ByteSize / 2 + 2)) 0 1 {}

end OPB

/-- Parse an OPB file (the dialect of `PBCatcher/OPBSpecCore.lean`: the
language of VeriPB's `opb_parser.rs`, restricted to canonical `x`-names and a
single leading objective): `*` comment lines, an optional `min:`/`max:`
objective with an optional constant as the first statement, constraints with
`>=`, `<=` or `=` (an `=` constraint becomes its
`≥` part followed by its `≤` part, which keeps VeriPB's constraint IDs),
optional `@label` prefixes, and variable names matching VeriPB's `Var`
token (see the module doc for the index assignment). Integers are
`[+-]?[0-9]+`. Each statement is on one line of its own and ends with `;`;
any other token is a parse error. A negative coefficient `-a·l` becomes
`a·¬l` with the right-hand side adjusted, and a negative right-hand side is
then clamped to `0`. The grammar is given above (byte-level OPB parser);
`parseOPBNamedRef` is the earlier string-based implementation of the same
function. `PBCatcher/OPBRefine.lean` proves `(parseOPBNamed s).toOption =
OPBSpec.opbSpec s` for every `s`. -/
def parseOPBNamed (s : String) : Except String OPBInstance := do
  let st ← OPB.parseWith s 0
  -- named variables mixed with `x<N>`: number the names from the largest
  -- `x<N>` index, now known
  let st ← if st.order.isEmpty || st.maxX == 0 then pure st else OPB.parseWith s st.maxX
  return { numVars := st.maxX + st.order.size, constrs := st.constrs,
           objective := st.objective, names := st.order.toList }

/-- Structural equality of two parsed OPB files (`Sat.PB.Constr` has no
`BEq` instance); used by the differential tests. -/
def OPBInstance.sameAs (a b : OPBInstance) : Bool :=
  let sameObj : Option OPBObjective → Option OPBObjective → Bool
    | none, none => true
    | some x, some y => x.terms == y.terms && x.offset == y.offset && x.fromMax == y.fromMax
    | _, _ => false
  a.numVars == b.numVars && a.names == b.names && sameObj a.objective b.objective &&
    a.constrs.size == b.constrs.size &&
    (a.constrs.zip b.constrs).all fun (x, y) => x.degree == y.degree && x.terms == y.terms

/-- Parse an OPB file into variable count, constraints and objective
(nonnegative literal terms plus an integer offset). -/
def parseOPBWithObj (s : String) :
    Except String (Nat × Array Sat.PB.Constr × Option OPBObjective) := do
  let inst ← parseOPBNamed s
  .ok (inst.numVars, inst.constrs, inst.objective)

/-- Parse an OPB file into an array of PB constraints and variable count
(the objective is dropped). -/
def parseOPB (s : String) : Except String (Nat × Array Sat.PB.Constr) := do
  let inst ← parseOPBNamed s
  .ok (inst.numVars, inst.constrs)

-- Command: load OPB + proof files, verify, register theorem
-- `opb_veripb_file name "path/to/opb" "path/to/proof"`
elab "opb_veripb_file " n:ident ppSpace
    opbPath:str ppSpace proofPath:str : command => do
  let name := (← getCurrNamespace) ++ n.getId
  liftTermElabM do
    let opbStr ← IO.FS.readFile (System.FilePath.mk opbPath.getString)
    let proofStr ← IO.FS.readFile
      (System.FilePath.mk proofPath.getString)
    let inst ← match parseOPBNamed opbStr with
      | .ok r => pure r
      | .error e => throwError "OPB parse error: {e}"
    let (_ctx, _ctx', proof) ←
      fromVeriPBDirect inst.constrs inst.numVars proofStr name
        (VarTable.ofList inst.names inst.numVars)
    Lean.logInfo m!"Registered {proof} : ∀ v, allSat v {name ++ `ctx} → False \
      (OPB: {inst.numVars} vars, {inst.constrs.size} constraints, fully verified)"

end PBCatcher
