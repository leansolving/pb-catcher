/-
Copyright (c) 2026 Stefan Szeider. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Szeider
-/
import PBCatcher.OPBSpecCore
import PBCatcher.FromVeriPB

/-!
# The instance of an OPB text (not trusted)

The trusted meaning of an OPB text is `PBCatcher/OPBSpecCore.lean` (§1 to §3).
This module continues it with the map from a file of the specification to the
instance the checker works on, to be compared with the byte-level parser
`PBCatcher.parseOPBNamed`:

* §4 Variable table: `x<N>` is index `N-1`, other names follow in order of
  first appearance; the parser's numbering.
* §5 Normal form: the map from constraints to the checker's `Sat.PB.Constr`
  (`Σ aᵢ·lᵢ ≥ d` with natural numbers) and from the objective to
  `PBCatcher.OPBObjective`.

`OPBDenotes s I` says that `I` is the instance the specification reads from the
text `s`. Nothing here is trusted: `PBCatcher/OPBSemantics.lean` proves that §5
keeps the meaning of §3 and that the table of §4 is injective on the names of
the file, so the checker's statements about the instance transfer to the text,
and `PBCatcher/OPBRefine.lean` proves that the parser computes `OPBDenotes`
(`parseOPBNamed_toOption`).
-/

namespace PBCatcher.OPBSpec

open Sat.PB

/-! ## §4 Variable table -/

/-- The terms of a statement. -/
def Stmt.terms : Stmt → List RawTerm
  | .objective o => o.terms
  | .constraint c => c.terms

/-- The statements of a file in the order of the text: the objective first. -/
def File.stmts (F : File) : List Stmt :=
  F.objective.toList.map .objective ++ F.constraints.map .constraint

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

/-- The constraints of a constraint line: `≥` as is, `≤` negated, `=` as `≥`
then `≤`. -/
def normConstraint (idx : String → Nat) : Constraint → List Constr
  | ⟨ts, .ge, d⟩ => [geForm idx ts d]
  | ⟨ts, .le, d⟩ => [geForm idx (negTerms ts) (-d)]
  | ⟨ts, .eq, d⟩ => [geForm idx ts d, geForm idx (negTerms ts) (-d)]

/-- The objective in minimization form with nonnegative coefficients: `max: f`
becomes `min: -f`; the offset collects the constant and the negative
coefficients. -/
def normObjective (idx : String → Nat) : Objective → OPBObjective
  | ⟨isMax, ts, k⟩ =>
    let ts' := if isMax then negTerms ts else ts
    let k' := if isMax then -k else k
    { terms := ts'.map fun t => normTerm t.coeff (t.lit idx),
      offset := k' + negSum ts', fromMax := isMax }

/-- The instance of a file. -/
def instanceOf (F : File) : OPBInstance where
  numVars := xBound F.stmts + (otherNames F.stmts).length
  constrs := (F.constraints.flatMap (normConstraint (varIndex F.stmts))).toArray
  objective := F.objective.map (normObjective (varIndex F.stmts))
  names := nameTable F.stmts

/-- The instance the specification reads from an OPB text. -/
def opbSpec (s : String) : Option OPBInstance := (readFile s).map instanceOf

/-- `I` is the instance of the OPB text `s`. -/
def OPBDenotes (s : String) (I : OPBInstance) : Prop := opbSpec s = some I

end PBCatcher.OPBSpec
