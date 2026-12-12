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
comment in `lakefile.toml`). The commands are cheap; OPB parsing and the
checker functions run in the precompiled modules. The closed term handed to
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

/-- `mkFormulaUnsatProof`, returning `none` if the checker rejects the
proof. -/
def mkFormulaUnsatProof? (tacName : Name) (constrsExpr numVarsExpr : Expr)
    (proofStr : String) (ref? : Option Syntax) (objExpr : Expr)
    (names : List (String × Nat)) : MetaM (Option Expr) := do
  let constrsExpr ← instantiateMVars constrsExpr
  let numVarsExpr ← instantiateMVars numVarsExpr
  let objExpr ← instantiateMVars objExpr
  let namesExpr ← if names.isEmpty then pure emptyNamesExpr
    else mkNamesExpr names
  let proofStrExpr := mkStrLit proofStr
  let args := #[constrsExpr, numVarsExpr, objExpr, namesExpr, proofStrExpr]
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

The commands read the claim to attempt (UNSAT, SAT, `BOUNDS lb ub`) from the
certificate's `conclusion` statement and evaluate the checker once with that
claim. The scan only chooses which proposition to attempt: a wrong choice makes
the native check reject, and the commands then take the claim from the checker
(`Fast.proofClaimFast?`), as before. The functions below read the end of the
text (the last statements and the lines of the `conclusion` and `output`
tokens), byte by byte, and allocate nothing but the tokens and the two lines
they return. This module is not precompiled, so they run in the interpreter
(about 0.3 µs per byte read); they never read the whole text of a certificate
in the format VeriPB writes (one statement per line, the footer at the end). -/

/-- The bytes `9`, `13`, `32` (tab, carriage return, space): the whitespace
inside a line that `String.trimAscii` removes. -/
@[inline] private def isLineBlank (b : UInt8) : Bool := b == 32 || b == 9 || b == 13

/-- The start of the line of `s` that contains byte `q` (the byte after the
previous line break, or 0). -/
private def lineStartAt (s : String) (q : Nat) : Nat := Id.run do
  let mut a := q
  while a > 0 && byteAt s (a - 1) != 10 do a := a - 1
  return a

/-- The end of the line of `s` that contains byte `q` (its line break, or the
end of the text). -/
private def lineEndAt (s : String) (q : Nat) : Nat := Id.run do
  let n := s.utf8ByteSize
  let mut b := q
  while b < n && byteAt s b != 10 do b := b + 1
  return b

/-- The line of `s` that contains byte `q`, without the line break: an element
of `s.splitOn "\n"`. -/
def lineAt (s : String) (q : Nat) : String :=
  String.Pos.Raw.extract s ⟨lineStartAt s q⟩ ⟨lineEndAt s q⟩

/-- Only blanks precede byte `q` on its line. -/
def atLineStart (s : String) (q : Nat) : Bool := Id.run do
  let mut a := q
  while a > 0 && byteAt s (a - 1) != 10 do
    if !isLineBlank (byteAt s (a - 1)) then return false
    a := a - 1
  return true

/-- The last line of `s` that ends at or before byte `b` (a line break or the
end of the text) and whose text, after leading blanks, starts with the bytes of
`kw`, without the line break; `none` if there is none. Reads the lines from
`b` backwards. -/
def lastLineStartingBefore? (s : String) (kw : String) (b : Nat) : Option String := Id.run do
  let k := kw.utf8ByteSize
  let mut b := b
  for _ in [0:b + 1] do
    let a := lineStartAt s b
    let mut j := a
    while j < b && isLineBlank (byteAt s j) do j := j + 1
    if j + k ≤ b then
      let mut ok := true
      for i in [0:k] do
        if byteAt s (j + i) != byteAt kw i then ok := false
      if ok then return some (String.Pos.Raw.extract s ⟨a⟩ ⟨b⟩)
    if a == 0 then return none
    b := a - 1
  return none

/-- The byte after the `k`-th last `;` of `s` outside `%` comments (`k ≥ 1`),
or `none`. A `%` starts a comment up to the end of its line, and a `;` outside
a comment is a token of its own, as in the certificate parser
(`PBCatcher.tokenStart`, `tokenStop`): the `k`-th last such byte is the `k`-th
last `;` token. -/
def afterLastSemicolon? (s : String) (k : Nat) : Option Nat := Id.run do
  let n := s.utf8ByteSize
  let mut left := k
  let mut b := n
  for _ in [0:n + 1] do
    let a := lineStartAt s b
    -- the end of the line's text outside a comment
    let mut c := a
    while c < b && byteAt s c != 37 do c := c + 1
    let mut q := c
    while q > a do
      q := q - 1
      if byteAt s q == 59 then
        left := left - 1
        if left == 0 then return some (q + 1)
    if a == 0 then return none
    b := a - 1
  return none

/-- The first token at or after byte `p` and its first byte. -/
private def tokenFrom (s : String) (p : Nat) : Option String × Nat :=
  (scanToken s p).1 |> fun t => (t, tokenStart s s.utf8ByteSize p)

/-- A `conclusion BOUNDS` bound token as the parser reads it (`parseBound`):
`INF` is `none`, otherwise a signed integer. -/
private def boundTok? (t : String) : Option (Option Int) :=
  if t == "INF" then some none else (intTokenVal? t).map some

/-- The claim stated by the last `conclusion` statement of the certificate
`s`, and the first byte of its `conclusion` token: the statement that follows
the third-last `;` token (in a certificate that ends with `output ... ;
conclusion ... ; end pseudo-Boolean proof ;`, the form of every accepted
certificate). `conclusion UNSAT` gives `.unsat`, `conclusion SAT` gives `.sat`,
`conclusion BOUNDS lb [: id] ub` gives `.bounds lb ub` (`INF` is `none`), in
VeriPB's orientation (the bounds are on the normalized min-form objective).
The rest of the statement (the constraint id, the solution) is not read.
`none` if the text does not have this form. -/
def scanConclusion? (s : String) : Option (Claim × Nat) := do
  let p ← afterLastSemicolon? s 3
  let (t1, pc) := tokenFrom s p
  guard (t1 == some "conclusion")
  let (_, p) := scanToken s p
  let (t2, p) := scanToken s p
  match t2 with
  | some "UNSAT" => return (.unsat, pc)
  | some "SAT" => return (.sat, pc)
  | some "BOUNDS" =>
    let (t3, p) := scanToken s p
    let lb ← boundTok? (← t3)
    let (t4, p) := scanToken s p
    let (t5, _) := if t4 == some ":" then
        -- the constraint id after `:` is skipped
        let (_, p) := scanToken s p
        scanToken s p
      else (t4, p)
    let ub ← boundTok? (← t5)
    return (.bounds lb ub, pc)
  | _ => none

/-- The claim of `scanConclusion?`. -/
def scanConclusionClaim? (s : String) : Option Claim := (scanConclusion? s).map (·.1)

/-- The rule of version 0.8.0 for the UNSAT entry point
(`Reflect.lastConclusionIsUnsat`: the last line that starts with `conclusion`
continues with `UNSAT`), on the line of the `conclusion` token at byte `pc`:
the token starts its line and the line continues with `UNSAT`. In a certificate
that the checker accepts, no line after that token's line starts with
`conclusion`, so this is the old rule unless the token does not start its line
and an earlier line of the certificate starts with `conclusion` followed by
`UNSAT` (a variable name at the start of a line). -/
def conclusionLineIsUnsat (s : String) (pc : Nat) : Bool :=
  atLineStart s pc && Reflect.lastConclusionIsUnsat (lineAt s pc)

/-- The note of `Reflect.outputClaimNote` (the last line that starts with
`output`), for a certificate whose `conclusion` token is at byte `pc`. If the
statement before the conclusion starts with an `output` token (all output
statements other than `output ... CONSTRAINTS`, which contain `;`), the note
is that token's line if the token starts it, and empty otherwise; else the
lines up to the conclusion token's line are read backwards. In a certificate
that the checker accepts this is the old note, unless a line between the
output token and the end of the text, or (when the output token does not start
its line) a line before it, starts with `output` (a variable name at the start
of a line). -/
def outputNoteAt (s : String) (pc : Nat) : String :=
  let viaToken : Option String := do
    let p ← afterLastSemicolon? s 4
    let (t, po) := tokenFrom s p
    guard (t == some "output")
    return if atLineStart s po then Reflect.outputClaimNote (lineAt s po) else ""
  match viaToken with
  | some note => note
  | none =>
    match lastLineStartingBefore? s "output" (lineEndAt s pc) with
    | some line => Reflect.outputClaimNote line
    | none => ""

/-- The output-claim note of an accepted certificate, from the result of
`scanConclusion?` (`outputNoteAt`). Without a scanned conclusion (which an
accepted certificate always has) the lines are read backwards from the end. -/
def scanOutputNote (s : String) : Option (Claim × Nat) → String
  | some (_, pc) => outputNoteAt s pc
  | none => match lastLineStartingBefore? s "output" s.utf8ByteSize with
    | some line => Reflect.outputClaimNote line
    | none => ""

/-- Whether the first attempt uses the UNSAT entry point: the scanned claim is
UNSAT, the normalized objective's constant is 0 (that entry point reads the
objective with constant 0), and the rule of version 0.8.0 on the conclusion's
line holds (`conclusionLineIsUnsat`), so that the proof term is the one that
version builds. -/
def scanUnsatEntry (s : String) (offset : Int) : Option (Claim × Nat) → Bool
  | some (.unsat, pc) => offset == 0 && conclusionLineIsUnsat s pc
  | _ => false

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
the normalized objective has constant 0 (or there is no objective), otherwise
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
    let maxNote (note : String) := (if fromMax then
      " [max: objective, bounds on its negation]" else "") ++ note
    let what (claim : Claim) (note : String) : String := match claim with
      | .unsat => "formulaUnsat" ++ note
      | .sat => "formulaSatisfiable" ++ note
      | .bounds lb ub =>
        s!"formulaBounds, {Reflect.showBound lb} ≤ objective ≤ \
          {Reflect.showBound ub}{maxNote note}"
    -- First attempt: the claim of the certificate's `conclusion` statement
    -- (`scanConclusion?`), one native evaluation; UNSAT through
    -- `Fast.checkProofBoolFast` (`mkFormulaUnsatProof?`) if `scanUnsatEntry`,
    -- otherwise through the claim entry point, which reads the file's constant
    -- (`eobj`, `obju` state it)
    let scan := scanConclusion? proofStr
    let unsatEntry := scanUnsatEntry proofStr offset scan
    if let some (claim, _) := scan then
      let proof? ← if unsatEntry then
          mkFormulaUnsatProof? `veripb_reflect constrsExpr numVarsExpr proofStr
            (some (← getRef)) objExpr inst.names
        else
          mkClaimProof? `veripb_reflect constrsExpr numVarsExpr objExpr offsetExpr
            proofStr claim (some (← getRef)) inst.names
      if let some proof := proof? then
        registerReflectThm name (Reflect.claimTypeExpr constrsExpr objExpr offsetExpr claim)
          proof (what claim (scanOutputNote proofStr scan))
        return
    -- Fallback, the claim path of version 0.8.0: no claim found, or the checker
    -- rejected the scanned claim. The UNSAT entry point of that version is not
    -- tried: it accepts only certificates whose conclusion the scan reads as
    -- UNSAT, and for those the first attempt evaluated it or the claim entry
    -- point with `.unsat`, which agrees with it (`hasUnsatConclusion` and the
    -- `.unsat` claim use the same footer rule).
    match Fast.proofClaimFast? inst.constrs inst.numVars objective offset
        inst.names proofStr with
    | none => throwError "VeriPB reflection checker rejected the proof"
    | some claim =>
      let proof ← mkClaimProof `veripb_reflect constrsExpr numVarsExpr objExpr
        offsetExpr proofStr claim (ref? := some (← getRef)) (names := inst.names)
      registerReflectThm name (Reflect.claimTypeExpr constrsExpr objExpr offsetExpr claim)
        proof (what claim (scanOutputNote proofStr scan))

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
    let fastExpr := mkApp2 (mkConst ``Fast.checkOPBBoolFast) opbExpr proofExpr
    match ← Lean.Meta.nativeEqTrue tacName fastExpr (axiomDeclRange? := ref?) with
    | .success ax => return some (mkApp3 (mkConst ``Fast.checkOPBBoolFast_sound) opbExpr proofExpr ax)
    | .notTrue => return none
  else
    let cExpr := mkTextClaimExpr c
    let fastExpr := mkApp3 (mkConst ``Fast.checkOPBClaimBoolFast) opbExpr proofExpr cExpr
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
(or there is none); otherwise (`min: 1 x1 7 ;`, or `min: -1 x1 ;`, whose normal
form `1 ~x1 - 1` has constant -1) it uses `Fast.checkOPBClaimBoolFast` with
`.unsat`, which checks `eobj` and `obju` against the file's constant; the
statement is `OPBUnsat text` either way. The claim `c` is read from the
certificate's `conclusion` statement at the end of the text
(`scanConclusionClaim?`), so the checker runs once; if no claim is found there
or the checker rejects it, the command runs the checker again to find the claim
(`Fast.proofClaimFast?`) and reports as before. The certificate text appears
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
    -- the text claim of a checker claim; `none` for BOUNDS without an objective
    let toTextClaim? : Claim → Option TextClaim
      | .unsat => some .unsat
      | .sat => some .sat
      | .bounds lb ub => inst.objective.map fun o =>
        if o.fromMax then .maxBounds (ub.map (- ·)) (lb.map (- ·)) else .minBounds lb ub
    let register (tc : TextClaim) (proof : Expr) (note : String) : TermElabM Unit := do
      let what := match tc with
        | .unsat => "OPBUnsat"
        | .sat => "OPBSatisfiable"
        | .minBounds lb ub =>
          s!"OPBMinBounds, {Reflect.showBound lb} ≤ min ≤ {Reflect.showBound ub}"
        | .maxBounds lb ub =>
          s!"OPBMaxBounds, {showMaxBound lb} ≤ max ≤ {showMaxBound ub}"
      registerReflectThm name (textClaimTypeExpr opbExpr tc) proof
        (what ++ " (statement about the OPB text)" ++ note)
    -- First attempt: the claim of the certificate's `conclusion` statement
    -- (`scanConclusion?`), one native evaluation; UNSAT through the entry point
    -- `Fast.checkOPBBoolFast` if `scanUnsatEntry`, otherwise through
    -- `Fast.checkOPBClaimBoolFast`, which reads the objective's constant. A
    -- BOUNDS claim on a file without an objective is left to the fallback,
    -- which reports it.
    let scan := scanConclusion? proofStr
    let unsatEntry := scanUnsatEntry proofStr inst.objOffset scan
    if let some tc := scan.bind (toTextClaim? ·.1) then
      if let some proof ← mkTextProof? `veripb_reflect opbStr proofStr tc unsatEntry
          (some (← getRef)) then
        register tc proof (scanOutputNote proofStr scan)
        return
    -- Fallback, the claim path of version 0.8.0: no claim found, a BOUNDS claim
    -- without an objective, or the checker rejected the scanned claim. The
    -- UNSAT entry point of that version is not tried: it accepts only
    -- certificates whose conclusion the scan reads as UNSAT, and for those the
    -- first attempt evaluated it or the claim entry point with `.unsat`, which
    -- agrees with it.
    match Fast.proofClaimFast? inst.constrs inst.numVars inst.objTerms inst.objOffset
        inst.names proofStr with
    | none => throwError "VeriPB reflection checker rejected the proof"
    | some claim =>
      let tc ← match toTextClaim? claim with
        | some tc => pure tc
        | none =>
          throwError "veripb_reflect: a BOUNDS conclusion about a formula without an \
            objective has no statement about the OPB text; use veripb_reflect_array"
      match ← mkTextProof? `veripb_reflect opbStr proofStr tc false (some (← getRef)) with
      | none => throwError "VeriPB reflection checker rejected the proof"
      | some proof => register tc proof (scanOutputNote proofStr scan)

end PBCatcher.Reflect
