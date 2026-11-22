/-
Copyright (c) 2026 Stefan Szeider. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Szeider
-/
import PBCatcher.FromVeriPB

/-!
# Specification of the OPB format

A declarative reading of an OPB file, to be compared with the byte-level parser
`PBCatcher.parseOPBNamed` (`PBCatcher/OPBRefine.lean` proves that the two agree).
The definitions work on the characters of the file (`String.toList`), by
structural or length-decreasing recursion over lists, without arrays or caches.

* §1 Lexical layer: lines, blank and comment lines, tokens.
* §2 Raw statements: objective and constraint lines with signed integer
  coefficients and named literals.
* §3 Meaning of a raw statement for an assignment of the variable names, over
  the integers (the textbook semantics of the format), and the file-level
  statements `OPBUnsat`, `OPBSatisfiable`, `OPBBounds`.
* §4 Variable table: `x<N>` is index `N-1`, other names follow in order of
  first appearance; the parser's numbering.
* §5 Normal form: the map from raw statements to the checker's `Sat.PB.Constr`
  (`Σ aᵢ·lᵢ ≥ d` with natural numbers) and to `PBCatcher.OPBObjective`.

`OPBDenotes s I` says that `I` is the instance the specification reads from the
text `s` (§1, §2, §4, §5).

What a reader must trust: a theorem stated with `OPBUnsat`, `OPBSatisfiable`
or `OPBBounds` mentions only §1 to §3. §4 and §5 enter only through
`OPBDenotes`, an intermediate: `PBCatcher/OPBSemantics.lean` proves that §5
preserves the meaning of §3 and that the table of §4 is injective on the names
of the file, so the checker's statements about the instance transfer to the
text (`OPBDenotes.claim`), and `PBCatcher/OPBRefine.lean` proves that the parser
computes `OPBDenotes` (`parseOPBNamed_toOption`).
-/

namespace PBCatcher.OPBSpec

open Sat.PB

/-! ## §1 Lexical layer -/

/-- Space, tab and CR: skipped before a token and at the start of a line. -/
def isBlank (c : Char) : Bool := c == ' ' || c == '\t' || c == '\r'

/-- Ends a piece: space, tab, `;` and LF (LF does not occur inside a line). -/
def isSep (c : Char) : Bool := c == ' ' || c == '\t' || c == ';' || c == '\n'

/-- The lines of a text: the pieces between LF characters (a text without LF
is one line; a final LF is followed by an empty last line). -/
def splitLines : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    if c == '\n' then [] :: splitLines cs
    else match splitLines cs with
      | l :: ls => (c :: l) :: ls
      | [] => [[c]]

/-- The relation of a constraint. -/
inductive Rel where
  | ge | le | eq
  deriving DecidableEq, Repr

/-- A token of a statement line. -/
inductive Token where
  /-- `;` -/
  | semi
  /-- `>=`, `<=` or `=` -/
  | rel (r : Rel)
  /-- any other piece -/
  | word (w : List Char)
  deriving DecidableEq, Repr

/-- A piece without its CRs at the end (CRs at its start are skipped as blanks). -/
def dropEndCR (p : List Char) : List Char :=
  (p.reverse.dropWhile (· == '\r')).reverse

/-- The tokens of a piece: a piece that starts with `>=`, `<=` or `=` is that
relation, followed by the rest of the piece as a word if the rest is nonempty;
any other piece is a word. -/
def classify : List Char → List Token
  | '>' :: '=' :: w => .rel .ge :: (if w.isEmpty then [] else [.word w])
  | '<' :: '=' :: w => .rel .le :: (if w.isEmpty then [] else [.word w])
  | '=' :: w => .rel .eq :: (if w.isEmpty then [] else [.word w])
  | w => [.word w]

/-- The tokens of a line: blanks are skipped; `;` is a token; otherwise a piece
is a maximal run of characters other than space, tab and `;`, and its tokens
are those of `classify` after its CRs at the end are dropped. -/
def tokens (l : List Char) : List Token :=
  match h : l.dropWhile isBlank with
  | [] => []
  | c :: r =>
    if c == ';' then .semi :: tokens r
    else classify (dropEndCR (c :: r.takeWhile (!isSep ·))) ++ tokens (r.dropWhile (!isSep ·))
termination_by l.length
decreasing_by
  all_goals
    have h1 := congrArg List.length h
    have h2 := (List.dropWhile_suffix (p := isBlank) (l := l)).length_le
    have h3 := (List.dropWhile_suffix (p := (!isSep ·)) (l := r)).length_le
    simp only [List.length_cons] at h1
    omega

/-! ## §2 Raw statements -/

/-- `[0-9]+`, read in decimal. -/
def natOf? (ds : List Char) : Option Nat :=
  if !ds.isEmpty && ds.all Char.isDigit then
    some (ds.foldl (fun n d => 10 * n + (d.toNat - '0'.toNat)) 0)
  else none

/-- `INT ::= [+-]?[0-9]+`. -/
def intOf? : List Char → Option Int
  | '-' :: ds => (natOf? ds).map fun (n : Nat) => -(n : Int)
  | '+' :: ds => (natOf? ds).map fun (n : Nat) => (n : Int)
  | ds => (natOf? ds).map fun (n : Nat) => (n : Int)

/-- First character of a variable name: `[a-zA-Z_]`. -/
def isVarStart (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || c == '_'

/-- Later character of a variable name: `[_a-zA-Z0-9\-^\[\]{}]`. -/
def isVarChar (c : Char) : Bool :=
  isVarStart c || c.isDigit || c == '-' || c == '^' || c == '[' || c == ']' ||
    c == '{' || c == '}'

/-- `VAR ::= [a-zA-Z_][_a-zA-Z0-9\-^\[\]{}]+` (at least two characters). -/
def isVar : List Char → Bool
  | c :: d :: ds => isVarStart c && (d :: ds).all isVarChar
  | _ => false

/-- `LIT ::= "~"? VAR`: whether the literal is negated, and the variable name. -/
def litOf? : List Char → Option (Bool × String)
  | '~' :: v => if isVar v then some (true, String.ofList v) else none
  | v => if isVar v then some (false, String.ofList v) else none

/-- `LABEL ::= "@"[a-zA-Z0-9_^\[\]{}]+` (labels have no meaning). -/
def isLabel : List Char → Bool
  | '@' :: c :: cs => (c :: cs).all fun c => isVarChar c && c != '-'
  | _ => false

/-- A term `coeff · lit` of a statement as written: a signed coefficient and a
named literal, negated (`~name`) iff `neg`. -/
structure RawTerm where
  coeff : Int
  neg : Bool
  name : String
  deriving DecidableEq, Repr

/-- A statement as written in the file. -/
inductive Stmt where
  /-- `min:`/`max:` (`isMax`) `Σ terms + const ;` -/
  | objective (isMax : Bool) (terms : List RawTerm) (const : Int)
  /-- `Σ terms rel rhs ;` -/
  | constraint (terms : List RawTerm) (rel : Rel) (rhs : Int)
  deriving DecidableEq, Repr

/-- The terms of a statement. -/
def Stmt.terms : Stmt → List RawTerm
  | .objective _ ts _ => ts
  | .constraint ts _ _ => ts

/-- The tokens of an objective after `min:`/`max:`: `(INT LIT)* [INT] ";"`;
the terms and the constant (`0` if absent). -/
def objBody : List Token → Option (List RawTerm × Int)
  | [.semi] => some ([], 0)
  | [.word w, .semi] => (intOf? w).map fun k => ([], k)
  | .word w :: .word l :: ts =>
    match intOf? w, litOf? l, objBody ts with
    | some c, some (n, x), some (rest, k) => some (⟨c, n, x⟩ :: rest, k)
    | _, _, _ => none
  | _ => none

/-- The tokens of a constraint after its label: `(INT LIT)* REL INT ";"`;
the terms, the relation and the right-hand side. -/
def constrBody : List Token → Option (List RawTerm × Rel × Int)
  | [.rel r, .word w, .semi] => (intOf? w).map fun d => ([], r, d)
  | .word w :: .word l :: ts =>
    match intOf? w, litOf? l, constrBody ts with
    | some c, some (n, x), some (rest, r, d) => some (⟨c, n, x⟩ :: rest, r, d)
    | _, _, _ => none
  | _ => none

/-- The statement of the tokens of a statement line:
`("min:" | "max:") objBody` or `[LABEL] constrBody`. -/
def readStmt : List Token → Option Stmt
  | .word w :: ts =>
    if w = ['m', 'i', 'n', ':'] then (objBody ts).map fun (t, k) => .objective false t k
    else if w = ['m', 'a', 'x', ':'] then (objBody ts).map fun (t, k) => .objective true t k
    else if w.head? = some '@' then
      if isLabel w then (constrBody ts).map fun (t, r, d) => .constraint t r d else none
    else (constrBody (.word w :: ts)).map fun (t, r, d) => .constraint t r d
  | ts => (constrBody ts).map fun (t, r, d) => .constraint t r d

/-- A line: blank (only spaces, tabs and CRs) or a comment (its first other
character is `*`) gives no statement; every other line is one statement. -/
def readLine (l : List Char) : Option (Option Stmt) :=
  match l.dropWhile isBlank with
  | [] => some none
  | c :: _ => if c == '*' then some none else (readStmt (tokens l)).map some

/-- The statements of a list of lines, in order; `none` if a line is not
blank, a comment, or a statement. -/
def readLines : List (List Char) → Option (List Stmt)
  | [] => some []
  | l :: ls =>
    match readLine l, readLines ls with
    | some st, some sts => some (st.toList ++ sts)
    | _, _ => none

/-- The statements of an OPB text. -/
def readFile (s : String) : Option (List Stmt) :=
  readLines (splitLines s.toList)

/-! ## §3 Meaning -/

/-- The value (`0`/`1`) of the literal of a term under an assignment `ρ` of
the variable names. -/
def RawTerm.litVal (ρ : String → Bool) (t : RawTerm) : Int :=
  if ρ t.name != t.neg then 1 else 0

/-- `Σ coeff · [lit]` over the integers. -/
def rawSum (ρ : String → Bool) : List RawTerm → Int
  | [] => 0
  | t :: ts => t.coeff * t.litVal ρ + rawSum ρ ts

/-- An assignment satisfies a statement: `Σ coeff · [lit] rel rhs` over the
integers; an objective line constrains nothing. -/
def Stmt.holds (ρ : String → Bool) : Stmt → Prop
  | .constraint ts .ge d => rawSum ρ ts ≥ d
  | .constraint ts .le d => rawSum ρ ts ≤ d
  | .constraint ts .eq d => rawSum ρ ts = d
  | .objective .. => True

/-- The objective of a file: its last objective line (`isMax`, terms, constant). -/
def lastObjective : List Stmt → Option (Bool × List RawTerm × Int)
  | [] => none
  | .objective m ts k :: sts => (lastObjective sts).or (some (m, ts, k))
  | .constraint .. :: sts => lastObjective sts

/-- The value `Σ coeff · [lit] + const` of an objective under `ρ`. -/
def objValue (ρ : String → Bool) (ts : List RawTerm) (k : Int) : Int := rawSum ρ ts + k

/-- `ρ` satisfies every constraint line of the statements. -/
def Solution (sts : List Stmt) (ρ : String → Bool) : Prop := ∀ st ∈ sts, st.holds ρ

/-- The objective value in minimization form: the value of the last objective
line, negated for `max:` (as VeriPB reads the file); `0` without one. -/
def minValue (sts : List Stmt) (ρ : String → Bool) : Int :=
  match lastObjective sts with
  | some (isMax, ts, k) => if isMax then - objValue ρ ts k else objValue ρ ts k
  | none => 0

/-- The OPB text `s` is well-formed and its constraints have no solution. -/
def OPBUnsat (s : String) : Prop :=
  ∃ sts, readFile s = some sts ∧ ∀ ρ, ¬ Solution sts ρ

/-- The OPB text `s` is well-formed and its constraints have a solution. -/
def OPBSatisfiable (s : String) : Prop :=
  ∃ sts, readFile s = some sts ∧ ∃ ρ, Solution sts ρ

/-- Bounds on `minValue` over the solutions of the OPB text `s` (`none` is
`INF`): `lb` is a lower bound (`none`: there is no solution), `ub` is attained
or undercut by a solution (`none`: no claim). -/
def OPBBounds (s : String) (lb ub : Option Int) : Prop :=
  ∃ sts, readFile s = some sts ∧
    (match lb with
     | none => ∀ ρ, ¬ Solution sts ρ
     | some lb => ∀ ρ, Solution sts ρ → lb ≤ minValue sts ρ) ∧
    (match ub with
     | none => True
     | some ub => ∃ ρ, Solution sts ρ ∧ minValue sts ρ ≤ ub)

/-! ## §4 Variable table (used by `OPBDenotes`, not by the statements of §3) -/

/-- `x<N>` with `N ≥ 1` written in decimal without leading zeros: `some (N-1)`. -/
def xIndex? (x : String) : Option Nat :=
  match x.toList with
  | 'x' :: d :: ds =>
    if '1' ≤ d && d ≤ '9' then (natOf? (d :: ds)).map (· - 1) else none
  | _ => none

/-- The variable names of the terms of all statements, in order (repetitions kept). -/
def termNames (sts : List Stmt) : List String :=
  sts.flatMap fun st => st.terms.map (·.name)

/-- Step of `xBound`: one above the largest `x<N>` index seen. -/
def xStep (m : Nat) (x : String) : Nat :=
  match xIndex? x with
  | some i => max m (i + 1)
  | none => m

/-- Step of `otherNames`: append a name that is not `x<N>` and not yet listed. -/
def nameStep (seen : List String) (x : String) : List String :=
  if (xIndex? x).isNone && !seen.contains x then seen ++ [x] else seen

/-- One above the largest `x<N>` index of the file (`0` if there is none). -/
def xBound (sts : List Stmt) : Nat := (termNames sts).foldl xStep 0

/-- The names that are not `x<N>`, in order of first appearance. -/
def otherNames (sts : List Stmt) : List String := (termNames sts).foldl nameStep []

/-- The index of a variable name: `N-1` for `x<N>`; above `xBound` for the
others, in order of first appearance. -/
def varIndex (sts : List Stmt) (x : String) : Nat :=
  match xIndex? x with
  | some i => i
  | none => xBound sts + (otherNames sts).idxOf x

/-- The table of the names that are not `x<N>`, with their indices. -/
def nameTable (sts : List Stmt) : List (String × Nat) :=
  (otherNames sts).mapIdx fun i x => (x, xBound sts + i)

/-! ## §5 Normal form (`OPBSemantics` proves that it preserves §3) -/

/-- The literal of a term under the index map `idx`. -/
def RawTerm.lit (idx : String → Nat) (t : RawTerm) : Literal :=
  if t.neg then .neg (idx t.name) else .pos (idx t.name)

/-- `c · l` with a nonnegative coefficient: `(-c) · ¬l` for `c < 0`. -/
def normTerm (c : Int) (l : Literal) : Term :=
  if c ≥ 0 then (c.toNat, l) else ((-c).toNat, l.negate)

/-- The sum of the negative coefficients. -/
def negSum (ts : List RawTerm) : Int := (ts.map fun t => min t.coeff 0).sum

/-- `Σ ts ≥ d` in normal form: nonnegative coefficients, the degree raised by
the absolute values of the negative coefficients and clamped at `0`. -/
def geForm (idx : String → Nat) (ts : List RawTerm) (d : Int) : Constr :=
  ⟨ts.map fun t => normTerm t.coeff (t.lit idx), (d - negSum ts).toNat⟩

/-- The terms with negated coefficients. -/
def negTerms (ts : List RawTerm) : List RawTerm :=
  ts.map fun t => { t with coeff := -t.coeff }

/-- The constraints of a statement: `≥` as is, `≤` negated, `=` as `≥` then
`≤`; an objective line gives none. -/
def normStmt (idx : String → Nat) : Stmt → List Constr
  | .constraint ts .ge d => [geForm idx ts d]
  | .constraint ts .le d => [geForm idx (negTerms ts) (-d)]
  | .constraint ts .eq d => [geForm idx ts d, geForm idx (negTerms ts) (-d)]
  | .objective .. => []

/-- The objective in minimization form with nonnegative coefficients: `max: f`
becomes `min: -f`; the offset collects the constant and the negative
coefficients. -/
def normObjective (idx : String → Nat) : Bool × List RawTerm × Int → OPBObjective
  | (isMax, ts, k) =>
    let ts' := if isMax then negTerms ts else ts
    let k' := if isMax then -k else k
    { terms := ts'.map fun t => normTerm t.coeff (t.lit idx),
      offset := k' + negSum ts', fromMax := isMax }

/-- The instance of a list of statements. -/
def instanceOf (sts : List Stmt) : OPBInstance where
  numVars := xBound sts + (otherNames sts).length
  constrs := (sts.flatMap (normStmt (varIndex sts))).toArray
  objective := (lastObjective sts).map (normObjective (varIndex sts))
  names := nameTable sts

/-- The instance the specification reads from an OPB text. -/
def opbSpec (s : String) : Option OPBInstance := (readFile s).map instanceOf

/-- `I` is the instance of the OPB text `s`. -/
def OPBDenotes (s : String) (I : OPBInstance) : Prop := opbSpec s = some I

end PBCatcher.OPBSpec
