/-
Copyright (c) 2026 Stefan Szeider. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Szeider
-/
import PBCatcher.Reflect
import PBCatcher.StepRefine
import PBCatcher.ReflectText

/-!
# Theorem-producing commands for the reflection checker

Two forms of theorems.

`veripb_reflect` states its theorem about the text `s` of the OPB file with
the predicates of the trusted module `PBCatcher/OPBSpecCore.lean`
(`OPBUnsat s`, `OPBSatisfiable s`, `OPBMinBounds s lb ub`,
`OPBMaxBounds s lb ub`). Its proof term is

```
Fast.checkOPBBoolFast_sound s c ax          -- or
Fast.checkOPBClaimBoolFast_sound s c k ax
```

where `c` is the certificate text, `k` the `TextClaim`, and
`ax : Fast.checkOPBBoolFast s c = true` the per-use axiom of one native
evaluation; the soundness theorems (`PBCatcher/ReflectText.lean`) contain the
parser proof and the fast = verified equalities below. The term contains the
two texts as string literals and no constraint array.

`veripb_reflect_array`, `mkFormulaUnsatProof` and `mkClaimProof` state
theorems about a constraint array and build proof terms of the following
shape (UNSAT case; the claim case is the same with `checkProofClaimBoolFast`,
`checkProofClaimBoolFast_eq`, `checkProofClaimBool` and
`checkProofClaim_sound`):

```
checkProof_sound c n o names s
  (Eq.trans (Eq.symm (Fast.StepRefine.checkProofBoolFast_eq c n o names s)) ax)
```

where `ax : Fast.checkProofBoolFast c n o names s = true` is the per-use axiom
that `Lean.Meta.nativeEqTrue` records after evaluating the fast checker
(`ReflectFast.lean`, compiled into the precompiled library `PBCatcherReflect`)
natively. The native evaluation is about the function that is compiled and
run, under its own name; the kernel checks the equality with the verified
checker (`StepRefine.lean`) and the soundness theorem (`Reflect.lean`). No
project-level `@[implemented_by]` remains other than constructor-index
functions `T.ctorIdx` of the form that Lean generates for inductive types
(the audit checks each against the generator's terms), and no `@[extern]`. The fast
checker calls `normalizeConstr`, which compiled code runs as
`normalizeConstrFast` through the `@[csimp]` rule
`NormRefine.normalizeConstr_eq_fast`, a kernel-checked theorem that the
compiler applies (it is not part of the produced proof terms, and need not
be: the evaluation axiom is about `Fast.checkProofBoolFast` as a Lean
function, and the rule only selects equal code for it).

This module is not precompiled: it imports the refinement proofs
(`PBCatcher.StepRefine`), which belong to the library `PBCatcher`, and a
precompiled module must not import a module of another library (see the
comment in `lakefile.toml`). OPB parsing and the checker functions run in
the precompiled modules. The claim scan (`scanConclusion?`, below) runs in
the interpreter on at most the last 4 MiB of the certificate, through
precompiled token functions. The closed term handed to
native evaluation (the two texts, the constraint array literal, or an
application's `encode …` term, applied to the checker) is compiled by
`nativeEqTrue` itself as an auxiliary definition, and that definition calls
the precompiled checker. A string literal costs nothing to compile, an array
literal is compiled term by term, so `veripb_reflect` is much cheaper than
`veripb_reflect_array` on large files.

Downstream projects that build their own `formulaUnsat` theorems import this
module (or `PBCatcher`) and call `PBCatcher.Reflect.mkFormulaUnsatProof`.
-/

namespace PBCatcher.Reflect

open Lean Lean.Meta Lean.Elab Lean.Elab.Command

/-- `h : verExpr = true` from the native axiom `ax : fastExpr = true` and
`eqThm : fastExpr = verExpr`, as `Eq.trans (Eq.symm eqThm) ax`. -/
def transferEqTrue (fastExpr verExpr eqThm ax : Expr) : Expr :=
  let boolTy := mkConst ``Bool
  mkApp6 (mkConst ``Eq.trans [Level.one]) boolTy verExpr fastExpr
    (mkConst ``Bool.true)
    (mkApp4 (mkConst ``Eq.symm [Level.one]) boolTy fastExpr verExpr eqThm) ax

/-- The arguments of the term `Fast.checkProofBoolFast constrs numVars obj
names proofStr` that `mkFormulaUnsatProof?` evaluates natively. -/
def unsatCheckArgs (constrsExpr numVarsExpr : Expr) (proofStr : String) (objExpr : Expr)
    (names : List (String × Nat)) : MetaM (Array Expr) := do
  let constrsExpr ← instantiateMVars constrsExpr
  let numVarsExpr ← instantiateMVars numVarsExpr
  let objExpr ← instantiateMVars objExpr
  let namesExpr ← if names.isEmpty then pure emptyNamesExpr
    else mkNamesExpr names
  let proofStrExpr := mkStrLit proofStr
  return #[constrsExpr, numVarsExpr, objExpr, namesExpr, proofStrExpr]

/-- `mkFormulaUnsatProof`, returning `none` if the checker rejects the
proof. -/
def mkFormulaUnsatProof? (tacName : Name) (constrsExpr numVarsExpr : Expr)
    (proofStr : String) (ref? : Option Syntax) (objExpr : Expr)
    (names : List (String × Nat)) : MetaM (Option Expr) := do
  let args ← unsatCheckArgs constrsExpr numVarsExpr proofStr objExpr names
  let fastExpr := mkAppN (mkConst ``Fast.checkProofBoolFast) args
  match ← Lean.Meta.nativeEqTrue tacName fastExpr (axiomDeclRange? := ref?) with
  | .success ax =>
    let verExpr := mkAppN (mkConst ``checkProofBool) args
    let eqThm := mkAppN (mkConst ``Fast.StepRefine.checkProofBoolFast_eq) args
    return some <| mkAppN (mkConst ``checkProof_sound)
      (args.push (transferEqTrue fastExpr verExpr eqThm ax))
  | .notTrue => return none

/-- Build a proof of `formulaUnsat constrs` from a VeriPB kernel proof.

`constrsExpr : Array Constr`, `numVarsExpr : Nat` and `objExpr : Objective`
must be closed terms (no free variables or metavariables); `objExpr`
defaults to the empty objective. `names` are the formula's variables not
written `x<N>` with their indices (`PBCatcher.OPBInstance.names`, default
`[]`). The proof text is checked by native evaluation of the fast checker
`Fast.checkProofBoolFast` through `Lean.Meta.nativeEqTrue`, which records a
per-use axiom `Fast.checkProofBoolFast constrs numVars obj names proofStr =
true` (the same mechanism as `native_decide`); the result is
`checkProof_sound constrs numVars obj names proofStr h : formulaUnsat constrs`,
where `h` rewrites the axiom with `Fast.StepRefine.checkProofBoolFast_eq`
(see the module docstring). An UNSAT conclusion is accepted only if the proof
logs no solution. The objective's constant is 0 on this path; for an objective
with another constant, `mkClaimProof` with the claim `.unsat` checks `eobj` and
`obju` against that constant (as `veripb_reflect_array` does).

Downstream tools that produce their own `formulaUnsat` theorems (for
example from an encoding function) should call this instead of building the
bridge term by hand. `tacName` labels the axiom; `ref?` sets its declaration
range for `#print axioms`-style tooling. -/
def mkFormulaUnsatProof (tacName : Name) (constrsExpr numVarsExpr : Expr)
    (proofStr : String) (ref? : Option Syntax := none)
    (objExpr : Expr := emptyObjectiveExpr)
    (names : List (String × Nat) := []) : MetaM Expr := do
  match ← mkFormulaUnsatProof? tacName constrsExpr numVarsExpr proofStr ref?
      objExpr names with
  | some proof => return proof
  | none => throwError "VeriPB reflection checker rejected the proof"

/-- `mkClaimProof`, returning `none` if the checker rejects the proof. -/
def mkClaimProof? (tacName : Name) (constrsExpr numVarsExpr objExpr offsetExpr : Expr)
    (proofStr : String) (claim : Claim) (ref? : Option Syntax)
    (names : List (String × Nat)) : MetaM (Option Expr) := do
  let constrsExpr ← instantiateMVars constrsExpr
  let numVarsExpr ← instantiateMVars numVarsExpr
  let objExpr ← instantiateMVars objExpr
  let offsetExpr ← instantiateMVars offsetExpr
  let namesExpr ← if names.isEmpty then pure emptyNamesExpr
    else mkNamesExpr names
  let args := #[constrsExpr, numVarsExpr, objExpr, offsetExpr, namesExpr,
    mkStrLit proofStr, Reflect.mkClaimExpr claim]
  let fastExpr := mkAppN (mkConst ``Fast.checkProofClaimBoolFast) args
  match ← Lean.Meta.nativeEqTrue tacName fastExpr (axiomDeclRange? := ref?) with
  | .success ax =>
    let verExpr := mkAppN (mkConst ``checkProofClaimBool) args
    let eqThm := mkAppN (mkConst ``Fast.StepRefine.checkProofClaimBoolFast_eq) args
    return some <| mkAppN (mkConst ``checkProofClaim_sound)
      (args.push (transferEqTrue fastExpr verExpr eqThm ax))
  | .notTrue => return none

/-- Build a proof of `claim.holds constrs obj offset` from a VeriPB kernel
proof, by native evaluation of `Fast.checkProofClaimBoolFast` (per-use axiom,
rewritten with `Fast.StepRefine.checkProofClaimBoolFast_eq` and passed to
`checkProofClaim_sound`, as in `mkFormulaUnsatProof`). The arguments must be
closed terms. -/
def mkClaimProof (tacName : Name) (constrsExpr numVarsExpr objExpr offsetExpr : Expr)
    (proofStr : String) (claim : Claim) (ref? : Option Syntax := none)
    (names : List (String × Nat) := []) : MetaM Expr := do
  match ← mkClaimProof? tacName constrsExpr numVarsExpr objExpr offsetExpr proofStr claim
      ref? names with
  | some proof => return proof
  | none => throwError "VeriPB reflection checker rejected the proof"

/-- Add the theorem `name : type := value`: type-check the proof term in
`MetaM` first, then add it with the kernel check run synchronously
(`Elab.async` off), so that "Registered" is printed only after the kernel
accepted the theorem. -/
def registerReflectThm (name : Name) (type value : Expr) (what : String) :
    TermElabM Unit := do
  Meta.check value
  unless ← isDefEq (← inferType value) type do
    throwError "veripb_reflect: proof term does not have the stated type {type}"
  withOptions (Elab.async.set · false) do
    addAndCompile <| Declaration.thmDecl {
      name
      levelParams := []
      type := type
      value := value
    }
  Lean.logInfo m!"Registered {name} : {what} (checked via reflection)"

/-! ## The claim of a certificate, read from its end

The commands first evaluate the checker once with the claim of the
certificate's `conclusion` statement, read from the end of the text
(`scanConclusion?`). The scan only chooses which proposition to attempt. It is
not a footer validator: it reads `x ; conclusion SAT ; y ;` as `.sat`, and the
native check decides. If the scan finds no claim (or reaches its byte budget),
the conclusion is BOUNDS on a file without an objective (`veripb_reflect`
only), or the checker rejects
the scanned claim, the commands run the code of version 0.8.0 (claim from the
checker, `Reflect.lastConclusionIsUnsat`, `Reflect.outputClaimNote`), unchanged
except for one skip: its UNSAT entry point is not evaluated again when the
first attempt evaluated the same term and it was rejected.

On certificates that the checker accepts, the result differs from version 0.8.0
in two known ways, both about line rules that 0.8.0 applies to the whole text:
(a) the proof term and its axiom use the claim entry point
(`Fast.checkOPBClaimBoolFast` with `.unsat`) instead of the UNSAT entry point
when the last line that starts, after blanks, with `conclusion` is a line of
the certificate body that continues after blanks with `UNSAT` (a variable
named `conclusionUNSAT...`, or variables `conclusion` and `UNSAT...` in a
`pol` step) and the real `conclusion` token does not start its line (0.8.0,
which reads the last line that starts with `conclusion`, took that body line
for the conclusion; the statement is the same);
(b) the output-claim note: 0.8.0 took it from the last line that starts with
`output`, which can be another line (a variable, or for example a continued
`def_order` name); the scan takes it from the real `output` statement when its
token starts its line and gives no note otherwise, as 0.8.0 did when no other
line starts with `output`.
The messages agree with 0.8.0 otherwise for evaluations that complete
normally; an exception inside the first native evaluation propagates, as one
inside an evaluation of 0.8.0 does.

The functions below read no byte before the last `scanBudgetBytes` bytes of
the text. This module is not precompiled, so they run in the interpreter; the
loops over bytes are calls of precompiled functions of `FromVeriPB.lean`
(`OPB.lineEnd`, `tokenStartFrom`, `tokenStop`, `scanToken`), and the
interpreter loops over regions of doubling length and the tokens in them only.

Bound on the bytes read, with `m = min n scanBudgetBytes` for a text of `n`
bytes: each call of a precompiled function starts at or after byte `n - m`
and reads at most `m` bytes. Outside the token loops the scan makes
`O(log m)` such calls (`lineStartIn?`: at most `2 log₂ m + 3`; each region
loop: at most `log₂ m + 2` regions, since the region length doubles in every
round), and the token loops read disjoint parts of the regions
(`lastLineStartingIn?` reads each line of a region once). The whole scan reads `O(m log m)`
bytes on every input. Measured on a laptop: 4 MiB of comment lines, blanks or
empty lines cost at most 0.02 s; 4 MiB of one-token lines cost about 1 s; one
4 MiB line of two-byte tokens, which both backward searches tokenize, about
2.2 s; a byte loop in the interpreter took 1.4 s for 4 MiB. -/

/-- The number of bytes at the end of a certificate that `scanConclusion?`
reads at most (4 MiB). A footer that starts further from the end takes the
path of version 0.8.0. -/
def scanBudgetBytes : Nat := 4 * 1024 * 1024

/-- The longest bound token of a `conclusion BOUNDS` statement that
`scanConclusion?` converts (40 bytes); a longer one takes the path of version
0.8.0, so that interpreted code does not convert a huge number. -/
def maxBoundTokenBytes : Nat := 40

/-- The start of the line of `s` that contains byte `q`, if it is after byte
`lo`, or 0; `none` if no line break lies in `[lo, q)` and `lo > 0`. The search
reads forward with the precompiled `OPB.lineEnd`: from `max lo (q - w)` with
`w` doubling until a line break lies before `q`, then by bisection to the last
one, so that the interpreter does not loop over bytes or lines. -/
private def lineStartIn? (s : String) (lo q : Nat) : Option Nat := Id.run do
  let mut w := 1
  -- no line break in `[hi, q)`
  let mut hi := q
  for _ in [0:64] do
    let c0 := max lo (q - w)
    if OPB.lineEnd s c0 < hi then
      -- a line break in `[x, y)`, none in `[y, q)`
      let mut x := c0
      let mut y := hi
      for _ in [0:64] do
        if y ≤ x + 1 then break
        let m := (x + y) / 2
        if OPB.lineEnd s m < y then x := m else y := m
      return some (x + 1)
    if c0 == lo then return if lo == 0 then some 0 else none
    hi := c0
    w := 2 * w
  return none

/-- The end of the line of `s` that contains byte `q` (its line break, or the
end of the text). -/
@[inline] private def lineEndAt (s : String) (q : Nat) : Nat := OPB.lineEnd s q

/-- The first token of `s` at or after byte `a` starts at byte `q`, read with
the precompiled `tokenStartFrom` and no byte beyond `q`. For a token start `q`
and the start `a` of its line, as below: only blanks are in the bytes
`[a, q)`. -/
@[inline] private def firstTokenAt (s : String) (a q : Nat) : Bool :=
  tokenStartFrom s (q + 1) a false == q

/-- The first line start of `s` at or after `x = max lo (b - w)`: 0 if `x = 0`,
and for `x = lo > 0` the first one after `lo` (byte `lo - 1` is not read). The
backward searches below read the bytes from there to `b` forward, as the
certificate parser does. -/
@[inline] private def regionStart (s : String) (lo b w : Nat) : Nat :=
  let x := max lo (b - w)
  if x == 0 then 0 else if x == lo then OPB.lineEnd s x + 1 else OPB.lineEnd s (x - 1) + 1

/-- The result of a backward search: found at a byte, the start of the text
reached, or the byte budget exhausted. -/
private inductive Found where
  | found (p : Nat)
  | textStart
  | exhausted

/-- The byte after the `k`-th last `;` (`k ≥ 1`) of `s` that lies before byte
`e` (a `;`, a line break or the end of the text) and outside a `%` comment,
reading no byte before `lo`. A `%` starts a comment up to the end of its line,
and a `;` outside a comment is a token of its own, as in the certificate parser
(`PBCatcher.tokenStart`, `tokenStop`). The search reads regions `[a, b)` that
start at a line start (so no comment is open there) backward from `e`, each
twice as long as the one before, token by token with the precompiled
`tokenStartFrom` (which skips blanks, line breaks and comments) and
`tokenStop`; the interpreter loops over regions and tokens, not over bytes or
lines. -/
private def afterLastSemicolonIn (s : String) (lo k e : Nat) : Found := Id.run do
  let mut left := k
  let mut b := e
  let mut w := 64
  for _ in [0:e + 128] do
    let x := max lo (b - w)
    let a := regionStart s lo b w
    if a ≤ b then
      -- the `;` tokens in `[a, b)`; no token crosses `b` (a `;`, a line break
      -- or the end of the text)
      let mut semis : Array Nat := #[]
      let mut t := tokenStartFrom s b a false
      while t < b do
        if byteAt s t == 59 then semis := semis.push t
        t := tokenStartFrom s b (tokenStop s b t) false
      if left ≤ semis.size then return .found (semis[semis.size - left]! + 1)
      left := left - semis.size
      if a == 0 then return .textStart
      if x == lo then return .exhausted
      -- the line break before `a`
      b := a - 1
    else if x == lo then return .exhausted
    w := 2 * w
  return .exhausted

/-- The bytes of `kw` are at byte `t` of `s`. -/
private def bytesAt (s kw : String) (t : Nat) : Bool := Id.run do
  for i in [0:kw.utf8ByteSize] do
    if byteAt s (t + i) != byteAt kw i then return false
  return true

/-- The last line of `s` that ends at or before byte `b` (a line break or the
end of the text) and whose text, after leading blanks, starts with the bytes of
`kw`, without the line break; `some none` if there is none, `none` if the
search would read a byte before `lo`. The lines are read in regions, as in
`afterLastSemicolonIn`: such a line is one whose first token starts with `kw`
(a comment ends at a line break, so only blanks precede the first token of a
line), and only the first token of each line is read. -/
private def lastLineStartingIn? (s : String) (kw : String) (lo b : Nat) :
    Option (Option String) := Id.run do
  let k := kw.utf8ByteSize
  let mut b := b
  let mut w := 64
  for _ in [0:b + 128] do
    let x := max lo (b - w)
    let a := regionStart s lo b w
    if a ≤ b then
      let mut hit : Option Nat := none
      -- `t` is the first token of its line: `a` is a line start, and after
      -- each token the loop continues at the end of its line (`OPB.lineEnd`,
      -- at most `b`, a line break or the end of the text), so each line of the
      -- region is read once and the interpreter loops over lines with a token
      let mut t := tokenStartFrom s b a false
      while t < b do
        if t + k ≤ b && bytesAt s kw t then hit := some t
        t := tokenStartFrom s b (OPB.lineEnd s t) false
      if let some h := hit then
        let ls := (lineStartIn? s a h).getD a
        return some (some (String.Pos.Raw.extract s ⟨ls⟩ ⟨lineEndAt s h⟩))
      if a == 0 then return some none
      if x == lo then return none
      b := a - 1
    else if x == lo then return none
    w := 2 * w
  return none

/-- The first token at or after byte `p` and its first byte. -/
private def tokenFrom (s : String) (p : Nat) : Option String × Nat :=
  ((scanToken s p).1, tokenStart s s.utf8ByteSize p)

/-- A `conclusion BOUNDS` bound token as the parser reads it (`parseBound`):
`INF` is `none`, otherwise a signed integer; `none` (no claim) for a token
longer than `maxBoundTokenBytes`. -/
private def boundTok? (t : String) : Option (Option Int) :=
  if t == "INF" then some none
  else if t.utf8ByteSize > maxBoundTokenBytes then none
  else (intTokenVal? t).map some

/-- What `scanConclusion?` reads from the end of a certificate. -/
structure ScannedConclusion where
  /-- The claim of the last `conclusion` statement, in VeriPB's orientation. -/
  claim : Claim
  /-- The rule of version 0.8.0 for the UNSAT entry point
  (`Reflect.lastConclusionIsUnsat`), on the line of the `conclusion` token: the
  token starts its line and the line continues with `UNSAT`. -/
  lineUnsat : Bool
  /-- The output-claim note (`Reflect.outputClaimNote`) of the `output`
  statement before the conclusion. -/
  note : String

/-- The last `conclusion` statement of the certificate `s`, read from the end
of the text, reading at most `budget` bytes before the end.

* The statement is the one after the third-last `;` token (in a certificate
  that ends with `output ... ; conclusion ... ; end pseudo-Boolean proof ;`,
  the form of every accepted certificate, that is the conclusion statement).
  `conclusion UNSAT` gives `.unsat`, `conclusion SAT` gives `.sat`,
  `conclusion BOUNDS lb [: id] ub` gives `.bounds lb ub` (`INF` is `none`);
  the rest (the constraint id, the solution) is not read.
* `lineUnsat`: the `conclusion` token starts its line and the line satisfies
  `Reflect.lastConclusionIsUnsat`.
* `note`: the statement before the conclusion starts after the previous `;`
  token (searched backwards from the conclusion, one walk). If its first token
  is `output`, the note is `Reflect.outputClaimNote` of that token's line if
  the token starts it, and empty otherwise; else (`output ... CONSTRAINTS`,
  whose formula contains `;`, or no `;` before it) the note of the last line
  before the end of the conclusion's line that starts with `output`.

`none` if the text does not have this form, a bound token is longer than
`maxBoundTokenBytes`, or the scan would read more than `budget` bytes. -/
def scanConclusion? (s : String) (budget : Nat := scanBudgetBytes) :
    Option ScannedConclusion := do
  let n := s.utf8ByteSize
  let lo := n - budget
  let .found p := afterLastSemicolonIn s lo 3 n | none
  let (t1, pc) := tokenFrom s p
  guard (t1 == some "conclusion")
  let (_, q) := scanToken s p
  let (t2, q) := scanToken s q
  let claim ← match t2 with
    | some "UNSAT" => some Claim.unsat
    | some "SAT" => some Claim.sat
    | some "BOUNDS" => do
      let (t3, q) := scanToken s q
      let lb ← boundTok? (← t3)
      let (t4, q) := scanToken s q
      let (t5, _) := if t4 == some ":" then
          -- the constraint id after `:` is skipped
          let (_, q) := scanToken s q
          scanToken s q
        else (t4, q)
      let ub ← boundTok? (← t5)
      some (Claim.bounds lb ub)
    | _ => none
  -- the line of the `conclusion` token
  let ac ← lineStartIn? s lo pc
  let lineUnsat := firstTokenAt s ac pc &&
    Reflect.lastConclusionIsUnsat (String.Pos.Raw.extract s ⟨ac⟩ ⟨lineEndAt s pc⟩)
  -- the statement before the conclusion; `p - 1` is its `;`
  let start : Nat ← match afterLastSemicolonIn s lo 1 (p - 1) with
    | .found q => some q
    | .textStart => some 0
    | .exhausted => none
  let outputTok : Option Nat := match tokenFrom s start with
    | (some "output", po) => some po
    | _ => none
  let note ← match outputTok with
    | some po => do
      let ao ← lineStartIn? s lo po
      if firstTokenAt s ao po then
        some (Reflect.outputClaimNote (String.Pos.Raw.extract s ⟨ao⟩ ⟨lineEndAt s po⟩))
      else some ""
    | none => do
      match ← lastLineStartingIn? s "output" lo (lineEndAt s pc) with
      | some line => some (Reflect.outputClaimNote line)
      | none => some ""
  return { claim, lineUnsat, note }

/-! ## `veripb_reflect_array`: theorems about the constraint array -/

/-- `veripb_reflect_array name "file.opb" "proof.pbp"` checks a VeriPB kernel
proof by reflection (native evaluation of the checker, `nativeEqTrue`: one
per-use axiom `_native.veripb_reflect.ax_*`, as `native_decide`; see
`mkFormulaUnsatProof`) and registers a theorem about the constraint array
that `parseOPBNamed` reads from the OPB file, matching the proof's conclusion
(which must close the proof: `output ... ; conclusion ... ; end
pseudo-Boolean proof ;`; an output claim `output
DERIVABLE|EQUISATISFIABLE|EQUIOPTIMAL FILE` is accepted when its bound-side
preconditions hold, `outputClaimOk`, but is not certified: the theorem is
the conclusion's):
* `conclusion UNSAT : id` (no logged solution): `name : formulaUnsat F`;
* `conclusion SAT [: lits]`: `name : formulaSatisfiable F`;
* `conclusion BOUNDS lb : id ub [: lits]`:
  `name : formulaBounds F obj offset lb ub` (`INF` is `none`).
The objective in the statement is the normalized min-form `objVal obj v +
offset` (normalized nonnegative terms `obj`, constant `offset`). For
`max: f` the parser negates the objective, so the statement is about `−f`:
`lb` gives `f ≤ −lb` for every solution and `ub` gives a solution with
`f ≥ −ub`. An UNSAT conclusion is checked by `Fast.checkProofBoolFast` when
the normalized objective has constant 0 (or there is no objective) and the
line of the `conclusion` statement starts with `conclusion UNSAT`, otherwise
by `Fast.checkProofClaimBoolFast` with the file's constant and the claim
`.unsat`; the statement is `formulaUnsat F` either way.

The claim to check is read from the certificate's `conclusion` statement, as
in `veripb_reflect`, with the same fallback.

This was the statement form of `veripb_reflect` before version 0.8.0. The
statement is about the array, which the OPB parser computed from the file;
`veripb_reflect` states the theorem about the OPB text instead. -/
elab "veripb_reflect_array " n:ident
    ppSpace opbFile:str ppSpace proofFile:str : command => do
  let name := (← getCurrNamespace) ++ n.getId
  let opbPath := opbFile.getString
  let proofPath := proofFile.getString
  liftTermElabM do
    let opbStr ← IO.FS.readFile (System.FilePath.mk opbPath)
    let proofStr ← IO.FS.readFile (System.FilePath.mk proofPath)
    let inst ← match PBCatcher.parseOPBNamed opbStr with
      | .ok r => pure r
      | .error e => throwError "OPB parse error: {e}"
    let (objective, offset, fromMax) : Objective × Int × Bool :=
      match inst.objective with
      | some o => (o.terms, o.offset, o.fromMax)
      | none => ([], 0, false)
    let constrsExpr ← mkConstrArrayExpr inst.constrs
    let numVarsExpr := mkRawNatLit inst.numVars
    let objExpr ← mkObjectiveExpr objective
    let offsetExpr := toExpr offset
    -- First attempt: the claim of the certificate's `conclusion` statement
    -- (`scanConclusion?`), one native evaluation. UNSAT goes through
    -- `Fast.checkProofBoolFast` (`mkFormulaUnsatProof?`) when the normalized
    -- objective's constant is 0 (that entry point reads the objective with
    -- constant 0) and the rule of version 0.8.0 holds on the conclusion's line
    -- (`lineUnsat`); otherwise through the claim entry point, which reads the
    -- file's constant (`eobj`, `obju` state it).
    let mut tried : Option Expr := none
    if let some r := scanConclusion? proofStr then
      let firstWhat := match r.claim with
        | .unsat => "formulaUnsat" ++ r.note
        | .sat => "formulaSatisfiable" ++ r.note
        | .bounds lb ub =>
          s!"formulaBounds, {Reflect.showBound lb} ≤ objective ≤ \
            {Reflect.showBound ub}{(if fromMax then
              " [max: objective, bounds on its negation]" else "") ++ r.note}"
      let mut proof? : Option Expr := none
      if r.claim == .unsat && offset == 0 && r.lineUnsat then
        tried := some (mkAppN (mkConst ``Fast.checkProofBoolFast)
          (← unsatCheckArgs constrsExpr numVarsExpr proofStr objExpr inst.names))
        proof? ← mkFormulaUnsatProof? `veripb_reflect constrsExpr numVarsExpr proofStr
          (some (← getRef)) objExpr inst.names
      else
        proof? ← mkClaimProof? `veripb_reflect constrsExpr numVarsExpr objExpr offsetExpr
          proofStr r.claim (some (← getRef)) inst.names
      if let some proof := proof? then
        registerReflectThm name (Reflect.claimTypeExpr constrsExpr objExpr offsetExpr r.claim)
          proof firstWhat
        return
    -- Fallback: the code of version 0.8.0, unchanged, except that its UNSAT
    -- entry point is skipped when the first attempt evaluated the same term.
    let maxNote := (if fromMax then
      " [max: objective, bounds on its negation]" else "") ++
      Reflect.outputClaimNote proofStr
    -- UNSAT without solution logging: the fast path through
    -- `Fast.checkProofBoolFast` (`mkFormulaUnsatProof?`), only when the
    -- normalized objective's constant is 0, since that entry point reads the
    -- objective with constant 0; otherwise the claim entry point below, which
    -- reads the file's constant, decides (`eobj`, `obju` state the constant)
    if Reflect.lastConclusionIsUnsat proofStr && offset == 0 then
      let repeated := tried == some (mkAppN (mkConst ``Fast.checkProofBoolFast)
        (← unsatCheckArgs constrsExpr numVarsExpr proofStr objExpr inst.names))
      if !repeated then
        if let some proof ← mkFormulaUnsatProof? `veripb_reflect
            constrsExpr numVarsExpr proofStr (some (← getRef)) objExpr inst.names then
          registerReflectThm name (mkApp (mkConst ``formulaUnsat) constrsExpr) proof
            ("formulaUnsat" ++ Reflect.outputClaimNote proofStr)
          return
      -- rejected: `proofClaimFast?` below rejects it too (`hasUnsatConclusion`
      -- and the `.unsat` claim use the same footer rule; they can only
      -- differ if the text scan and the parser disagree on the conclusion)
    match Fast.proofClaimFast? inst.constrs inst.numVars objective offset
        inst.names proofStr with
    | none => throwError "VeriPB reflection checker rejected the proof"
    | some claim =>
      let proof ← mkClaimProof `veripb_reflect constrsExpr numVarsExpr objExpr
        offsetExpr proofStr claim (ref? := some (← getRef)) (names := inst.names)
      let what := match claim with
        | .unsat => "formulaUnsat" ++ Reflect.outputClaimNote proofStr
        | .sat => "formulaSatisfiable" ++ Reflect.outputClaimNote proofStr
        | .bounds lb ub =>
          s!"formulaBounds, {Reflect.showBound lb} ≤ objective ≤ \
            {Reflect.showBound ub}{maxNote}"
      registerReflectThm name (Reflect.claimTypeExpr constrsExpr objExpr offsetExpr claim)
        proof what

/-! ## `veripb_reflect`: theorems about the OPB text -/

/-- The default limit (16 MB) of `veripb_reflect` on the OPB text: the largest OPB
file, in bytes, whose text is put into a theorem statement; a larger file is
refused (pass a larger limit with the argument `(maxOPBBytes := n)`, or use
`veripb_reflect_array`, which states the theorem about the parsed constraint
array). The cost of the text form grows linearly and stays small (measured on a
laptop, against 0.5 s for the import alone: 1 MB 0.5 s, 10 MB 1.0 s, 100 MB
7.7 s and 3.5 GB of memory; the kernel check of the theorem takes milliseconds),
but the `.olean` of the module grows by the size of the text, and the statement
carries it. The limit covers the OPB files of this repository (at most 163 kB)
and 776 of the 875 linear PB24 competition instances. -/
def defaultMaxOPBBytes : Nat := 16000000

/-- The optional trailing argument of `veripb_reflect` that sets the size limit on
the OPB text in bytes (default `defaultMaxOPBBytes`). -/
syntax maxOPBBytesArg := "(" &"maxOPBBytes" " := " num ")"

/-- `Expr` of a text claim. -/
def mkTextClaimExpr : TextClaim → Expr
  | .unsat => mkConst ``TextClaim.unsat
  | .sat => mkConst ``TextClaim.sat
  | .minBounds lb ub => mkApp2 (mkConst ``TextClaim.minBounds) (toExpr lb) (toExpr ub)
  | .maxBounds lb ub => mkApp2 (mkConst ``TextClaim.maxBounds) (toExpr lb) (toExpr ub)

/-- Statement of a text claim about the OPB text `opbExpr`: `TextClaim.meaning`
unfolded, a predicate of `PBCatcher/OPBSpecCore.lean`. -/
def textClaimTypeExpr (opbExpr : Expr) : TextClaim → Expr
  | .unsat => mkApp (mkConst ``OPBSpec.OPBUnsat) opbExpr
  | .sat => mkApp (mkConst ``OPBSpec.OPBSatisfiable) opbExpr
  | .minBounds lb ub => mkApp3 (mkConst ``OPBSpec.OPBMinBounds) opbExpr (toExpr lb) (toExpr ub)
  | .maxBounds lb ub => mkApp3 (mkConst ``OPBSpec.OPBMaxBounds) opbExpr (toExpr lb) (toExpr ub)

/-- The term that `mkTextProof?` evaluates natively:
`Fast.checkOPBBoolFast opbStr proofStr` (for `c = .unsat` with `unsatEntry`)
or `Fast.checkOPBClaimBoolFast opbStr proofStr c`. -/
def textCheckExpr (opbStr proofStr : String) (c : TextClaim) (unsatEntry : Bool) : Expr :=
  if unsatEntry && c == .unsat then
    mkApp2 (mkConst ``Fast.checkOPBBoolFast) (mkStrLit opbStr) (mkStrLit proofStr)
  else
    mkApp3 (mkConst ``Fast.checkOPBClaimBoolFast) (mkStrLit opbStr) (mkStrLit proofStr)
      (mkTextClaimExpr c)

/-- A proof of the text claim `c` about the OPB text `opbStr` from the
certificate `proofStr`, by one native evaluation of
`Fast.checkOPBBoolFast opbStr proofStr` (for `c = .unsat` with `unsatEntry`)
or `Fast.checkOPBClaimBoolFast opbStr proofStr c`, recorded by `nativeEqTrue`
as a per-use axiom; the result is `Fast.checkOPBBoolFast_sound opbStr proofStr
ax` or `Fast.checkOPBClaimBoolFast_sound opbStr proofStr c ax`. The term
contains the two texts as string literals and no constraint array. `none` if
the checker rejects. -/
def mkTextProof? (tacName : Name) (opbStr proofStr : String) (c : TextClaim)
    (unsatEntry : Bool) (ref? : Option Syntax) : MetaM (Option Expr) := do
  let opbExpr := mkStrLit opbStr
  let proofExpr := mkStrLit proofStr
  if unsatEntry && c == .unsat then
    let fastExpr := textCheckExpr opbStr proofStr c unsatEntry
    match ← Lean.Meta.nativeEqTrue tacName fastExpr (axiomDeclRange? := ref?) with
    | .success ax => return some (mkApp3 (mkConst ``Fast.checkOPBBoolFast_sound) opbExpr proofExpr ax)
    | .notTrue => return none
  else
    let cExpr := mkTextClaimExpr c
    let fastExpr := textCheckExpr opbStr proofStr c unsatEntry
    match ← Lean.Meta.nativeEqTrue tacName fastExpr (axiomDeclRange? := ref?) with
    | .success ax =>
      return some (mkApp4 (mkConst ``Fast.checkOPBClaimBoolFast_sound) opbExpr proofExpr cExpr ax)
    | .notTrue => return none

/-- A bound of `OPBMaxBounds` for the messages (`none` is `-INF`). -/
private def showMaxBound : Option Int → String
  | none => "-INF"
  | some v => toString v

/-- `veripb_reflect name "file.opb" "proof.pbp"` checks a VeriPB kernel proof
by reflection and registers a theorem about the text of the OPB file, stated
with the predicates of the trusted module `PBCatcher/OPBSpecCore.lean`
(`text` is the file's content as a string literal):
* `conclusion UNSAT : id` (no logged solution): `name : OPBUnsat text`;
* `conclusion SAT [: lits]`: `name : OPBSatisfiable text`;
* `conclusion BOUNDS lb : id ub [: lits]` on a `min: f` file:
  `name : OPBMinBounds text lb ub` (every solution has `f ≥ lb`, some
  solution has `f ≤ ub`; `INF` is `none`);
* `conclusion BOUNDS lb : id ub [: lits]` on a `max: f` file:
  `name : OPBMaxBounds text (-ub) (-lb)` (VeriPB's bounds are on `-f`: every
  solution has `f ≤ -lb`, some solution has `f ≥ -ub`; `INF` is `none`).
A BOUNDS conclusion about a file without an objective is refused (no
statement about the text is offered; `veripb_reflect_array` states it about
the array). The conclusion must close the proof (`output ... ; conclusion ...
; end pseudo-Boolean proof ;`); an output claim other than `NONE` is checked
on its bound side only and is not part of the theorem.

The proof is one native evaluation (`nativeEqTrue`, one per-use axiom
`_native.veripb_reflect.ax_*`, as `native_decide`) of
`Fast.checkOPBBoolFast text cert` or `Fast.checkOPBClaimBoolFast text cert c`,
which parse the text and run the fast checker, and the kernel-checked
soundness theorem `Fast.checkOPBBoolFast_sound` or
`Fast.checkOPBClaimBoolFast_sound` (`PBCatcher/ReflectText.lean`) applied to
that axiom. `conclusion UNSAT` uses `Fast.checkOPBBoolFast`, which reads the
objective with constant 0, only when the normalized objective has constant 0
(or there is none) and the line of the `conclusion` statement starts with
`conclusion UNSAT`; otherwise (`min: 1 x1 7 ;`, or `min: -1 x1 ;`, whose normal
form `1 ~x1 - 1` has constant -1) it uses `Fast.checkOPBClaimBoolFast` with
`.unsat`, which checks `eobj` and `obju` against the file's constant; the
statement is `OPBUnsat text` either way. The claim `c` is read from the
certificate's `conclusion` statement at the end of the text
(`scanConclusion?`), so the checker runs once. If the scan finds no claim,
the claim is BOUNDS on a file without an objective, or the checker rejects
the scanned claim, the command runs the code of version 0.8.0 and reports as
that version did. That code reads the claim with `Fast.proofClaimFast?` and
then evaluates the checker natively, so the checker runs again. The certificate text appears
only in the proof term. Files above
`defaultMaxOPBBytes` bytes (16,000,000) are refused, since the text becomes part
of the statement and of the `.olean`; the optional trailing argument
`(maxOPBBytes := n)` sets another limit:
`veripb_reflect name "file.opb" "proof.pbp" (maxOPBBytes := 20000000)`. The
command does not fall back to `veripb_reflect_array`, because that would change
the statement without the user asking for it. -/
elab "veripb_reflect " n:ident
    ppSpace opbFile:str ppSpace proofFile:str lim:(maxOPBBytesArg)? : command => do
  let name := (← getCurrNamespace) ++ n.getId
  let opbPath := opbFile.getString
  let proofPath := proofFile.getString
  let limit ← match lim with
    | none => pure defaultMaxOPBBytes
    | some arg => match arg with
      | `(maxOPBBytesArg| (maxOPBBytes := $k:num)) => pure k.getNat
      | _ => throwUnsupportedSyntax
  liftTermElabM do
    let opbStr ← IO.FS.readFile (System.FilePath.mk opbPath)
    if opbStr.utf8ByteSize > limit then
      throwError "veripb_reflect: the OPB file has {opbStr.utf8ByteSize} bytes, above the \
        limit of {limit} bytes for a text in a theorem statement; raise it with the \
        argument `(maxOPBBytes := {opbStr.utf8ByteSize})` after the file names, or use \
        `veripb_reflect_array` (theorem about the parsed constraint array)"
    let proofStr ← IO.FS.readFile (System.FilePath.mk proofPath)
    let inst ← match PBCatcher.parseOPBNamed opbStr with
      | .ok r => pure r
      | .error e => throwError "OPB parse error: {e}"
    let opbExpr := mkStrLit opbStr
    -- First attempt: the claim of the certificate's `conclusion` statement
    -- (`scanConclusion?`), one native evaluation. UNSAT goes through the entry
    -- point `Fast.checkOPBBoolFast` when the normalized objective's constant is
    -- 0 (that entry point reads the objective with constant 0) and the rule of
    -- version 0.8.0 holds on the conclusion's line (`lineUnsat`); otherwise
    -- through `Fast.checkOPBClaimBoolFast`, which reads the constant. A BOUNDS
    -- claim on a file without an objective is left to the fallback.
    let mut tried : Option Expr := none
    if let some r := scanConclusion? proofStr then
      let tc? : Option TextClaim := match r.claim, inst.objective with
        | .unsat, _ => some .unsat
        | .sat, _ => some .sat
        | .bounds lb ub, some o =>
          some (if o.fromMax then .maxBounds (ub.map (- ·)) (lb.map (- ·)) else .minBounds lb ub)
        | .bounds _ _, none => none
      if let some tc := tc? then
        let unsatEntry := r.claim == .unsat && inst.objOffset == 0 && r.lineUnsat
        tried := some (textCheckExpr opbStr proofStr tc unsatEntry)
        if let some proof ← mkTextProof? `veripb_reflect opbStr proofStr tc unsatEntry
            (some (← getRef)) then
          let what := match tc with
            | .unsat => "OPBUnsat"
            | .sat => "OPBSatisfiable"
            | .minBounds lb ub =>
              s!"OPBMinBounds, {Reflect.showBound lb} ≤ min ≤ {Reflect.showBound ub}"
            | .maxBounds lb ub =>
              s!"OPBMaxBounds, {showMaxBound lb} ≤ max ≤ {showMaxBound ub}"
          registerReflectThm name (textClaimTypeExpr opbExpr tc) proof
            (what ++ " (statement about the OPB text)" ++ r.note)
          return
    -- Fallback: the code of version 0.8.0, unchanged, except that its UNSAT
    -- entry point is skipped when the first attempt evaluated the same term.
    let note := Reflect.outputClaimNote proofStr
    -- UNSAT without solution logging: the entry point `Fast.checkOPBBoolFast`,
    -- only when the normalized objective's constant is 0 (that entry point
    -- reads the objective with constant 0); otherwise the claim entry point
    -- `Fast.checkOPBClaimBoolFast` with `.unsat` below, which reads it
    if Reflect.lastConclusionIsUnsat proofStr && inst.objOffset == 0 &&
        tried != some (textCheckExpr opbStr proofStr .unsat true) then
      if let some proof ← mkTextProof? `veripb_reflect opbStr proofStr .unsat true
          (some (← getRef)) then
        registerReflectThm name (textClaimTypeExpr opbExpr .unsat) proof
          ("OPBUnsat (statement about the OPB text)" ++ note)
        return
    match Fast.proofClaimFast? inst.constrs inst.numVars inst.objTerms inst.objOffset
        inst.names proofStr with
    | none => throwError "VeriPB reflection checker rejected the proof"
    | some claim =>
      let tc : TextClaim ← match claim, inst.objective with
        | .unsat, _ => pure .unsat
        | .sat, _ => pure .sat
        | .bounds lb ub, some o =>
          pure (if o.fromMax then .maxBounds (ub.map (- ·)) (lb.map (- ·)) else .minBounds lb ub)
        | .bounds _ _, none =>
          throwError "veripb_reflect: a BOUNDS conclusion about a formula without an \
            objective has no statement about the OPB text; use veripb_reflect_array"
      match ← mkTextProof? `veripb_reflect opbStr proofStr tc false (some (← getRef)) with
      | none => throwError "VeriPB reflection checker rejected the proof"
      | some proof =>
        let what := match tc with
          | .unsat => "OPBUnsat"
          | .sat => "OPBSatisfiable"
          | .minBounds lb ub =>
            s!"OPBMinBounds, {Reflect.showBound lb} ≤ min ≤ {Reflect.showBound ub}"
          | .maxBounds lb ub =>
            s!"OPBMaxBounds, {showMaxBound lb} ≤ max ≤ {showMaxBound ub}"
        registerReflectThm name (textClaimTypeExpr opbExpr tc) proof
          (what ++ " (statement about the OPB text)" ++ note)

end PBCatcher.Reflect
