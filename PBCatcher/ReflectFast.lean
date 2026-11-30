/-
Copyright (c) 2026 Stefan Szeider. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Szeider
-/
import PBCatcher.ReflectCheck

/-!
# Fast reflection checker (runtime replacement)

Runtime implementation of the verified reflection checker
(`PBCatcher.Reflect.checkProofBool` and `PBCatcher.Reflect.proofClaim?`, see
`Reflect.lean`). The theorem-producing commands (`ReflectCmd.lean` and the
application modules) evaluate the functions of this file natively, under
their own names: `checkProofBoolFast` and `checkProofClaimBoolFast`, and
for `veripb_reflect` the entry points on the OPB text `checkOPBBoolFast` and
`checkOPBClaimBoolFast` (`Reflect.lean`), which parse the text and call them.

**Proved equal to the verified checker.** The `nativeEqTrue` axiom
produced by `veripb_reflect_array` states that `Fast.checkProofBoolFast` (or
`Fast.checkProofClaimBoolFast`) returns `true` on the given input. The
produced proof term rewrites this with `StepRefine.checkProofBoolFast_eq`
(or `StepRefine.checkProofClaimBoolFast_eq`) to the statement about the
verified checker and applies its soundness theorem, so the kernel checks the
link. No project-level `@[implemented_by]` remains other than
constructor-index functions `T.ctorIdx` of the form that Lean generates for
inductive types (the audit checks each against the generator's terms), and
no `@[extern]`.
The verified normalizer `PBCatcher.normalizeConstr` (called here and in
shared functions such as `rupNegate`, `substGoal` and `conclusionClaim`)
runs as `normalizeConstrFast` in compiled code through the `@[csimp]` rule
`NormRefine.normalizeConstr_eq_fast` (`NormalizeRefine.lean`, imported via
`ReflectCheck.lean`): Lean accepts a rule for any constant of type
`@f = @g`; the audit (`scripts/Axioms.lean`) requires each rule to
be a theorem in its strict list, which the kernel checks.

The fast path computes the same results as the verified loop (proved, see
above) and takes the same steps; it carries some of them out differently: a
run of consecutive weakenings in a pol step is normalized once and done in one
pass on a block (`weakenRunF`), the solution check at the conclusion uses a
hash set (`conclusionClaimF`), the goal tests of `red`, `dom` and `obju` on
long goals use hash tables (`trivialByPairF`, `impliesSyntacticL`), a subproof
runs on the database itself and erases its ids afterwards when its steps pass
the frame tests (section "Subproofs on the live database"), the goals of a
`red`/`dom` subproof are looked up in a table built before it (`goalTable`),
and the RUP check keeps its assignment in a byte array or, for a few far-apart
variables, in a hash map (`rupDense`). Otherwise every operation below mirrors its verified
counterpart in `ReflectCheck.lean`, including term order: normalization
happens at the same points and produces the same term order
(`PBCatcher.normalizeArrays` is an exact simulation of
`PBCatcher.normalizeConstr`), and RUP propagation makes the same single pass
over the same hint constraints.

**Representation.** A constraint is stored as two parallel `Array Nat`
fields: coefficients and literal codes (`2*v` for `x_v`, `2*v+1` for
`¬x_v`). Small `Nat`s are unboxed scalars in the Lean runtime, so this
avoids the per-term heap objects of `List (Nat × Literal)`.
-/

namespace PBCatcher.Reflect.Fast

/-- Literal code of a `Sat.PB.Literal` (`2*v` positive, `2*v+1` negative): the
encoding `PBCatcher.normalizeArrays` is specified against. -/
abbrev encLit : Sat.PB.Literal → Nat := PBCatcher.litCode

/-- Inverse of `encLit`. -/
abbrev decLit : Nat → Sat.PB.Literal := PBCatcher.litOfCode

/-- Constraint `Σ coeffs[i] * lit(lits[i]) ≥ degree` in parallel-array form.

`split` records structural knowledge used to pick a cheap exact
normalization path. A *block* is a term range with no zero coefficient, no
repeated literal and no complementary pair; the verified normalizer is the
identity on a block. The encoding is:
* `split = 0`: nothing known (general normalization);
* `0 < split = coeffs.size`: the whole term list is one block;
* `0 < split < coeffs.size`: `[0, split)` and `[split, size)` are both blocks
  (the result of adding two normalized constraints).
Every operation below maintains this invariant; it is never assumed without
having been established by `normalizeFConstr`, `blockOf`, or an operation
that provably preserves it. -/
structure FConstr where
  coeffs : Array Nat
  lits : Array Nat
  degree : Nat
  split : Nat := 0
  deriving Inhabited

/-- Checker state: constraint database plus bookkeeping. -/
structure FBoolCheckState where
  db : Std.HashMap Nat FConstr
  origConstrs : Array Constr
  objective : Objective
  offset : Int := 0
  curObj : Objective
  curOffset : Int := 0
  best : Option Int
  bestWit : Option Int
  chk : Bool := true
  hasObj : Bool := true
  coreOnly : Bool := false
  nextId : Nat
  numVars : Nat
  formulaSize : Nat
  coreIds : Std.HashSet Nat := {}
  s2c : Bool := false
  orders : List (String × Sat.PB.Dominance.OrderData) := []
  ord : Option (Sat.PB.Dominance.OrderData × List Sat.PB.Literal) := none
  /-- Lazily built indices over `db` for the database goals of `red`, checked
  `delc` and `dom` (`extendIdx`): the ids of the constraints containing a
  variable, the ids of the constraints by the key of their normal form (`hashKey`),
  the bound below which every id present in `db` is indexed (`0`: nothing
  is), and the number of ids indexed since the last rebuild. An id is never
  reused and the constraint at an id never changes, so an entry stays valid
  until its id leaves `db`; every lookup filters by presence in the database
  it queries (`goalDb` for the candidates, `lookupDb` in `inDbIdx`, `freshDb`
  in `domFreshF`). Entries of deleted ids are dropped by the periodic rebuild
  in `extendIdx`. `withLocalDb` resets everything. -/
  occIdx : Std.HashMap Nat (Array Nat) := {}
  normIdx : Std.HashMap (Nat × List (Nat × Nat)) (Array Nat) := {}
  idxUpTo : Nat := 0
  idxCount : Nat := 0
  deriving Inhabited

/-- `isBlock` on literal codes below `n² + 8` (a bitmap of size `maxLit + 2`),
otherwise a pairwise O(n²) scan. -/
def isBlockDense (coeffs lits : Array Nat) : Bool := Id.run do
  let n := coeffs.size
  if n == 0 then return true
  let mut maxLit := 0
  for i in [:n] do
    if coeffs[i]! == 0 then return false
    if lits[i]! > maxLit then maxLit := lits[i]!
  if maxLit + 2 > n * n + 8 then
    -- sparse literal codes: pairwise scan instead of a bitmap
    for i in [:n] do
      let v := lits[i]! / 2
      for j in [i+1:n] do
        if lits[j]! / 2 == v then return false
    return true
  let mut seen : Array Bool := Array.replicate (maxLit + 2) false
  for i in [:n] do
    let l := lits[i]!
    if seen[l]! || seen[l ^^^ 1]! then return false
    seen := seen.set! l true
  return true

/-- Largest literal code (`0` for none). -/
def maxCode (lits : Array Nat) : Nat := lits.foldl max 0

/-- `true` iff the literal codes of a constraint with `n` terms are used
directly by `isBlock`: few terms, or codes dense enough for a bitmap of
size `maxCode + 2`.
Otherwise the codes are renamed densely first (`PBCatcher.denseRename`). -/
@[inline] def keepCodes (n : Nat) (lits : Array Nat) : Bool :=
  n < PBCatcher.normRenameMinLen || n != lits.size ||
    PBCatcher.normDenseOk n (maxCode lits + 2)

/-- `true` iff the term list is a block: no zero coefficient, no repeated
literal, no complementary pair. Sparse literal codes are renamed densely
(`PBCatcher.denseRename`), which keeps equality and complementarity of the
codes, so the test is linear in the number of terms. -/
def isBlock (coeffs lits : Array Nat) : Bool :=
  if keepCodes coeffs.size lits then isBlockDense coeffs lits
  else match PBCatcher.denseRename lits with
    | some (ds, _) => isBlockDense coeffs ds
    | none => isBlockDense coeffs lits

/-- `split` value for a term list: `size` if it is a block, else `0`. -/
def blockOf (coeffs lits : Array Nat) : Nat :=
  if isBlock coeffs lits then coeffs.size else 0

def toFConstr (c : Constr) : FConstr :=
  let ts := c.terms.toArray
  let coeffs := ts.map (·.1)
  let lits := ts.map (encLit ·.2)
  ⟨coeffs, lits, c.degree, blockOf coeffs lits⟩

def fromFConstr (c : FConstr) : Constr := Id.run do
  let mut terms : List Sat.PB.Term := []
  for k in [:c.coeffs.size] do
    let i := c.coeffs.size - 1 - k
    terms := (c.coeffs[i]!, decLit c.lits[i]!) :: terms
  return ⟨terms, c.degree⟩

def FConstr.coeffSum (c : FConstr) : Nat :=
  c.coeffs.foldl (· + ·) 0

def FConstr.isContra (c : FConstr) : Bool :=
  c.coeffSum < c.degree

/-- Negate with a precomputed coefficient sum `cs`. Flipping every literal
keeps blocks blocks. -/
def FConstr.negateWith (c : FConstr) (cs : Nat) : FConstr :=
  ⟨c.coeffs, c.lits.map (· ^^^ 1), cs - c.degree + 1, c.split⟩

def FConstr.negate (c : FConstr) : FConstr :=
  c.negateWith c.coeffSum

/-- Second half of `rupNegateF` (mirrors `PBCatcher.Reflect.rupNegate`) on an
already normalized constraint: negate, or the negated terms with degree `0`
when the target is contradictory on its own. -/
def rupNegateWith (nf : FConstr) : FConstr :=
  let cs := nf.coeffSum
  if nf.degree ≤ cs then nf.negateWith cs
  else ⟨nf.coeffs, nf.lits.map (· ^^^ 1), 0, nf.split⟩

/-- Concatenation (mirrors `PBCatcher.addConstrs`). Two blocks give a two-block
constraint; anything else loses the structure. -/
def addFConstrs (c1 c2 : FConstr) : FConstr :=
  let n1 := c1.coeffs.size
  let n2 := c2.coeffs.size
  let split :=
    if n1 == 0 then c2.split
    else if n2 == 0 then c1.split
    else if c1.split == n1 && c2.split == n2 then n1
    else 0
  ⟨c1.coeffs ++ c2.coeffs, c1.lits ++ c2.lits, c1.degree + c2.degree, split⟩

/-- Scaling by `k > 0` keeps blocks blocks (no zeros, literals unchanged,
a blocked pair stays blocked); `k = 0` zeroes everything. -/
def mulFConstr (c : FConstr) (k : Nat) : FConstr :=
  ⟨c.coeffs.map (k * ·), c.lits, k * c.degree, if k == 0 then 0 else c.split⟩

/-- Ceiling division by `k > 0` keeps positive coefficients positive. Only
applied to normalized inputs, which have no complementary pair, so blocks
stay blocks. -/
def divFConstr (c : FConstr) (k : Nat) : FConstr :=
  ⟨c.coeffs.map (Sat.PB.ceilDiv · k), c.lits, Sat.PB.ceilDiv c.degree k,
    if k == 0 then 0 else c.split⟩

/-- Saturation keeps blocks blocks unless the degree is `0`, which zeroes
every coefficient. (The degree is bound first, so that the map does not
capture `c` and can update `c.coeffs` in place.) -/
def saturateFConstr (c : FConstr) : FConstr :=
  let d := c.degree
  ⟨c.coeffs.map (min · d), c.lits, d, if d == 0 then 0 else c.split⟩

/-- Remove every term of variable `varIdx` and subtract the removed
coefficients from the degree, truncated at 0 (mirrors
`PBCatcher.weakenConstr`; the caller normalizes first, as the verified
`execPolOne` does). Removing terms from a block leaves a block, so the
structural flag is adjusted rather than dropped. -/
def weakenFConstr (c : FConstr) (varIdx : Nat) : FConstr := Id.run do
  let n := c.lits.size
  let mut cs : Array Nat := Array.mkEmpty n
  let mut ls : Array Nat := Array.mkEmpty n
  let mut removed := 0
  let mut removedBefore := 0  -- removed terms with index < c.split
  for i in [:n] do
    if c.lits[i]! / 2 == varIdx then
      removed := removed + c.coeffs[i]!
      if i < c.split then removedBefore := removedBefore + 1
    else
      cs := cs.push c.coeffs[i]!
      ls := ls.push c.lits[i]!
  let split := if c.split == 0 then 0 else c.split - removedBefore
  return ⟨cs, ls, c.degree - removed, split⟩

/-- Rebuild a constraint from per-term coefficients `cs'` over the literals
`c.lits`, dropping the zero coefficients (`Sat.PB.stripZero`). The literals
of the kept terms are a subset of `c.lits`, so a block stays a block. -/
def stripZeroF (c : FConstr) (cs' : Array Nat) (degree : Nat) : FConstr := Id.run do
  let n := c.lits.size
  let mut cs : Array Nat := Array.mkEmpty n
  let mut ls : Array Nat := Array.mkEmpty n
  for i in [:n] do
    let a := cs'[i]!
    if a != 0 then
      cs := cs.push a
      ls := ls.push c.lits[i]!
  let split := if n != 0 && c.split == n then cs.size else 0
  return ⟨cs, ls, degree, split⟩

/-- Mirrors `Sat.PB.cgDivConstr` (`k c`). Literal code `2v+1` is negated. -/
def cgDivFConstr (c : FConstr) (k : Nat) : FConstr := Id.run do
  let n := c.lits.size
  let mut cs : Array Nat := Array.mkEmpty n
  let mut off := 0
  for i in [:n] do
    let a := c.coeffs[i]!
    if c.lits[i]! % 2 == 1 then
      cs := cs.push (a / k)
      off := off + a % k
    else
      cs := cs.push (Sat.PB.ceilDiv a k)
  return stripZeroF c cs (Sat.PB.ceilDiv (c.degree - off) k)

/-- Mirrors `Sat.PB.mirConstr` (`k n`). -/
def mirFConstr (c : FConstr) (k : Nat) : FConstr :=
  let r := c.degree % k
  stripZeroF c (c.coeffs.map (Sat.PB.mirF k r ·)) (Sat.PB.ceilDiv c.degree k * r)

/-- Mirrors `Sat.PB.mirVarConstr` (`k m`). -/
def mirVarFConstr (c : FConstr) (k : Nat) : FConstr := Id.run do
  let n := c.lits.size
  let mut off := 0
  for i in [:n] do
    if c.lits[i]! % 2 == 1 then
      off := off + Sat.PB.mirShift k c.coeffs[i]!
  let d := c.degree + off
  let r := d % k
  let mut cs : Array Nat := Array.mkEmpty n
  let mut mins := 0
  for i in [:n] do
    let a := c.coeffs[i]!
    if c.lits[i]! % 2 == 1 then
      let m := min (Sat.PB.mirShift k a) r
      cs := cs.push (Sat.PB.ceilDiv a k * r - m)
      mins := mins + m
    else
      cs := cs.push (Sat.PB.mirF k r a)
  return stripZeroF c cs (Sat.PB.mirF k r d - mins)

/-- General exact normalization through `PBCatcher.normalizeArraysCore`; the
result is flagged as a block when the one-pass path completed. -/
def normalizeGeneralF (c : FConstr) : FConstr :=
  let (cs, ls, d, isBlk) := PBCatcher.normalizeArraysCore c.coeffs c.lits c.degree
  ⟨cs, ls, d, if isBlk then cs.size else blockOf cs ls⟩

/-- Exact normalization of a two-block constraint (see `FConstr.split`),
given the position `look l` of each literal `l` in the second block
(`c.coeffs.size` if it does not occur there).

On `c1 ++ c2` with both parts blocks, the verified normalizer
(`PBCatcher.normalizeConstr`) proceeds as follows: for each term of `c1` in
order, its only possible complement is the unique term of `c2` with the
opposite literal; if `min ≤ degree` the pair is cancelled and the degree
reduced, otherwise the process is blocked (handled by the general
algorithm). No term of `c2` has a complement after it. Then like terms are
merged into their first occurrence, i.e. each `c2` term whose literal occurs
in `c1` is added to that `c1` term. The result lists the surviving `c1`
terms in order, then the surviving `c2` terms in order. A blocked pair
falls back to `PBCatcher.normalizeArraysCore` on the unmodified constraint;
partial cancellations are discarded. -/
@[specialize] def normalizeTwoBlocksLook (look : Nat → Nat) (c : FConstr) : FConstr := Id.run do
  let n := c.coeffs.size
  let split := c.split
  let n2 := n - split
  let noIdx := n
  -- remaining c2 coefficients after cancellation / merging (0 = consumed)
  let mut rem : Array Nat := Array.mkEmpty n2
  for j in [split:n] do
    rem := rem.push c.coeffs[j]!
  let mut deg := c.degree
  let mut outC : Array Nat := Array.mkEmpty n
  let mut outL : Array Nat := Array.mkEmpty n
  for i in [:split] do
    let l := c.lits[i]!
    let mut a := c.coeffs[i]!
    let j := look (l ^^^ 1)
    if j != noIdx then
      let b := rem[j - split]!
      let m := min a b
      if m > deg then
        -- blocked cancellation: replay the full process exactly
        return normalizeGeneralF c
      a := a - m
      rem := rem.set! (j - split) (b - m)
      deg := deg - m
    if a > 0 then
      let j' := look l
      if j' != noIdx then
        a := a + rem[j' - split]!
        rem := rem.set! (j' - split) 0
      outC := outC.push a
      outL := outL.push l
  for j in [split:n] do
    let b := rem[j - split]!
    if b > 0 then
      outC := outC.push b
      outL := outL.push c.lits[j]!
  return ⟨outC, outL, deg, outC.size⟩

/-- `normalizeTwoBlocksLook` with an index array of size `maxLit + 2` as the
lookup. Literal codes too sparse for it (`PBCatcher.normDenseOk`) are handed
to `sparse` (see `normalizeTwoBlocks`), so the largest code is computed once,
in the first pass. -/
def normalizeTwoBlocksWith (sparse : Unit → FConstr) (c : FConstr) : FConstr := Id.run do
  let n := c.coeffs.size
  let split := c.split
  let mut maxLit := 0
  for i in [:n] do
    if c.lits[i]! > maxLit then maxLit := c.lits[i]!
  if !PBCatcher.normDenseOk n (maxLit + 2) then
    return sparse ()
  let noIdx := n
  -- index of each c2 literal
  let mut idx : Array Nat := Array.replicate (maxLit + 2) noIdx
  for j in [split:n] do
    idx := idx.set! c.lits[j]! j
  return normalizeTwoBlocksLook (fun l => idx[l]!) c

/-- `normalizeTwoBlocksWith` with the general algorithm for sparse codes. -/
def normalizeTwoBlocksDense (c : FConstr) : FConstr :=
  normalizeTwoBlocksWith (fun _ => normalizeGeneralF c) c

/-- The first position `j' ≥ j` below `n` holding the literal code `l`, else `n`. -/
def twoScanPos (lits : Array Nat) (l n j : Nat) : Nat :=
  if _ : j < n then (if lits[j]! == l then j else twoScanPos lits l n (j + 1)) else n
termination_by n - j

/-- Term count below which `normalizeTwoBlocksSparse` finds the second-block
positions by a linear scan of the second block (`twoScanPos`, O(n₁ n₂)
comparisons and no scratch array) instead of renaming the literal codes. -/
def twoScanMaxLen : Nat := 40

/-- Sparse fallback of `normalizeTwoBlocks`: below `twoScanMaxLen` terms the
merge with a linear scan of the second block as the lookup; otherwise
`normalizeTwoBlocksDense` on densely renamed literal codes (the output codes
are mapped back), so the time is linear in the number of terms plus the
renaming (`PBCatcher.denseRename`). -/
def normalizeTwoBlocksSparse (c : FConstr) : FConstr :=
  if c.coeffs.size < twoScanMaxLen then
    normalizeTwoBlocksLook (fun l => twoScanPos c.lits l c.coeffs.size c.split) c
  else match PBCatcher.denseRename c.lits with
    | some (ds, inv) =>
      let r := normalizeTwoBlocksDense { c with lits := ds }
      { r with lits := r.lits.map (PBCatcher.renCode inv) }
    | none => normalizeGeneralF c

/-- Exact normalization of a two-block constraint: the linear merge on dense
literal codes, `normalizeTwoBlocksSparse` (a scan of the second block below
`twoScanMaxLen` terms, else renaming) on sparse ones. -/
def normalizeTwoBlocks (c : FConstr) : FConstr :=
  normalizeTwoBlocksWith (fun _ => normalizeTwoBlocksSparse c) c

/-- Exact simulation of `PBCatcher.normalizeConstr`, dispatching on the known
structure: identity on a block, linear merge for two blocks, otherwise the
general algorithm `PBCatcher.normalizeArraysCore`. -/
def normalizeFConstr (c : FConstr) : FConstr :=
  let n := c.coeffs.size
  if c.split == 0 || n == 0 then normalizeGeneralF c
  else if c.split == n then c
  else normalizeTwoBlocks c

/-- Mirrors `PBCatcher.Reflect.rupNegate`. -/
def rupNegateF (c : FConstr) : FConstr :=
  rupNegateWith (normalizeFConstr c)

/-! ### Pol RPN -/

inductive FStackElem where
  | constr : FConstr → FStackElem
  | nat : Nat → FStackElem

def execFPolOne (db : Std.HashMap Nat FConstr)
    (stack : List FStackElem) (op : PBCatcher.PolOp) :
    Option (List FStackElem) :=
  match op with
  | .pushId id => match db[id]? with
    | some c => some (.constr c :: stack)
    | none => none
  | .pushNat n => some (.nat n :: stack)
  | .pushLitAxiom lit => match PBCatcher.opbLitToPB lit with
    | .ok pbLit => some (.constr ⟨#[1], #[encLit pbLit], 0, 1⟩ :: stack)
    | .error _ => none
  | .add => match stack with
    | .constr c2 :: .constr c1 :: rest =>
      some (.constr (addFConstrs c1 c2) :: rest)
    | _ => none
  | .mul => match stack with
    | .nat k :: .constr c :: rest =>
      some (.constr (mulFConstr c k) :: rest)
    | _ => none
  | .div => match stack with
    | .nat k :: .constr c :: rest =>
      if k == 0 then none
      else some (.constr (divFConstr (normalizeFConstr c) k) :: rest)
    | _ => none
  | .saturate => match stack with
    | .constr c :: rest =>
      some (.constr (saturateFConstr (normalizeFConstr c)) :: rest)
    | _ => none
  | .weaken varName => match stack with
    | .constr c :: rest =>
      if varName.startsWith "x" then
        match (varName.drop 1).toString.toNat? with
        | some n => if n > 0 then
            some (.constr (weakenFConstr (normalizeFConstr c) (n - 1)) :: rest)
          else none
        | none => none
      else none
    | _ => none
  | .lowerRhs => match stack with
    | .nat k :: .constr c :: rest =>
      -- lowering the degree keeps the term structure (and the block flag)
      let nc := normalizeFConstr c
      some (.constr { nc with degree := nc.degree - k } :: rest)
    | _ => none
  | .divVar => match stack with
    | .nat k :: .constr c :: rest =>
      if k == 0 then none
      else some (.constr (cgDivFConstr (normalizeFConstr c) k) :: rest)
    | _ => none
  | .mir => match stack with
    | .nat k :: .constr c :: rest =>
      if k == 0 then none
      else some (.constr (mirFConstr (normalizeFConstr c) k) :: rest)
    | _ => none
  | .mirVar => match stack with
    | .nat k :: .constr c :: rest =>
      if k == 0 then none
      else some (.constr (mirVarFConstr (normalizeFConstr c) k) :: rest)
    | _ => none

/-! ### Runs of weakenings

A `pol` step may weaken the same stack top by thousands of variables in a
row (`x1 w x2 w …`). The verified `execPolOne` normalizes before each
weakening and `weakenFConstr` copies both arrays, so a run of `k` weakenings
of an `n`-term constraint costs `k · n`. `execFPolOps` instead hands a
maximal run of valid weakenings (`weakVarOf?`) to `weakenRunF`, which
normalizes once and, when the normalized constraint is a block (the flag
`split = size`), removes the terms of all the run's variables in one pass
(`weakenByF`). A block has no zero coefficient, no repeated literal and no
complementary pair, the verified normalizer is the identity on it
(`FConstrRefine.normalizeConstr_blk`), and removing terms keeps it a
block, so every intermediate normalization of the sequential semantics is
the identity. The degree after the run is the degree minus the sum of the
removed coefficients, truncated at `0`, as after the sequential steps
(`(d - a) - b = d - (a + b)` in `Nat`). A variable weakened twice, or
absent from the constraint, removes nothing; a variable occurring with both
signs cannot occur in a block. A normalized constraint that is not a block
(it keeps a complementary pair blocked by the degree guard) is weakened
step by step, exactly as before. `FConstrRefine.execFPolOps_eq` proves the
result equal to the verified sequential semantics. -/

/-- The variable index of a weakening operation `xN w` that `execFPolOne`
accepts (`N > 0`, index `N - 1`); `none` for every other operation. -/
def weakVarOf? : PBCatcher.PolOp → Option Nat
  | .weaken varName =>
    if varName.startsWith "x" then
      match (varName.drop 1).toString.toNat? with
      | some n => if n > 0 then some (n - 1) else none
      | none => none
    else none
  | _ => none

/-- Remove every term whose variable satisfies `rm` and subtract the removed
coefficients from the degree, truncated at 0: `weakenFConstr` for a set of
variables (one pass). The block flag is adjusted as in `weakenFConstr`. -/
def weakenByF (c : FConstr) (rm : Nat → Bool) : FConstr := Id.run do
  let n := c.lits.size
  let mut cs : Array Nat := Array.mkEmpty n
  let mut ls : Array Nat := Array.mkEmpty n
  let mut removed := 0
  let mut removedBefore := 0  -- removed terms with index < c.split
  for i in [:n] do
    if rm (c.lits[i]! / 2) then
      removed := removed + c.coeffs[i]!
      if i < c.split then removedBefore := removedBefore + 1
    else
      cs := cs.push c.coeffs[i]!
      ls := ls.push c.lits[i]!
  let split := if c.split == 0 then 0 else c.split - removedBefore
  return ⟨cs, ls, c.degree - removed, split⟩

/-- The weakenings by `v` and then by each of `vs`, each applied to the
normalized operand (the sequential semantics of `execFPolOne`). -/
def weakenRunF (c : FConstr) (v : Nat) (vs : List Nat) : FConstr :=
  let c0 := normalizeFConstr c
  if c0.split == c0.coeffs.size then
    let s : Std.HashSet Nat := (v :: vs).foldl (fun s x => s.insert x) {}
    weakenByF c0 (fun x => s.contains x)
  else
    vs.foldl (fun c x => weakenFConstr (normalizeFConstr c) x) (weakenFConstr c0 v)

/-- Runs `execFPolOne` over the operations, except that a maximal run of
valid weakenings of the stack top is executed by `weakenRunF`. -/
def execFPolOps (db : Std.HashMap Nat FConstr) :
    List PBCatcher.PolOp → List FStackElem → Option (List FStackElem)
  | [], stack => some stack
  | op :: rest, stack =>
    match weakVarOf? op with
    | some v =>
      match stack with
      | .constr c :: st =>
        let p : PBCatcher.PolOp → Bool := fun o => (weakVarOf? o).isSome
        let vs := (rest.takeWhile p).filterMap weakVarOf?
        execFPolOps db (rest.dropWhile p) (.constr (weakenRunF c v vs) :: st)
      | _ => none
    | none =>
      match execFPolOne db stack op with
      | some s => execFPolOps db rest s
      | none => none
termination_by ops => ops.length
decreasing_by
  all_goals simp_wf
  all_goals
    have := (List.dropWhile_suffix (l := rest) (p := fun o => (weakVarOf? o).isSome)).length_le
    omega

def execFPolRPNBool (ops : List PBCatcher.PolOp)
    (db : Std.HashMap Nat FConstr) : Option FConstr :=
  match execFPolOps db ops [] with
  | some [.constr c] => some c
  | _ => none

/-! ### RUP verification (unit propagation)

Mirrors `PBCatcher.Reflect.verifyRupBool`: the same resolved hint list in the
same order (no implicit `~`, all ids resolved first), the same assignment
size `varBound hs`, ONE pass over the hints, the same slack, and within a
constraint the same forced literals applied in term order. The accepted set
equals the verified one by construction: both run the same single pass, so
no confluence argument is needed. The assignment is a `ByteArray` indexed by
variable (`0` unassigned, `1` true, `2` false), so a literal with code
`2v + p` is true iff `asgn[v] = p + 1` and false iff `asgn[v] = 2 - p`.

Within one constraint the verified checker computes the forced literals
(unassigned, coefficient above the slack) before assigning any of them and
reports a conflict when a forced literal is already false at its turn. Here
the second pass decides "unassigned at the start of this constraint" on the
fly: the only variables that change during the pass are those it assigns,
and it marks them (byte `3` true, `4` false; listed in `setVars`), so a
currently assigned literal was forced iff its variable is marked; a forced
literal that is now false is a conflict, every other assigned literal is
skipped, exactly as in `assignLits`. After the pass the marks are removed
(`unmarkVars`). -/

/-- `1 +` the largest variable of the constraints (`0` if none); mirrors
`varBound`. -/
def varBoundF (hs : Array FConstr) : Nat := Id.run do
  let mut m := 0
  for c in hs do
    for l in c.lits do
      if l / 2 + 1 > m then m := l / 2 + 1
  return m

/-- Value of variable `v` (`0` unassigned, also out of range). -/
@[inline] def asgnGet (asgn : ByteArray) (v : Nat) : UInt8 :=
  if h : v < asgn.size then asgn[v] else 0

/-- Zero-filled byte array of size `n`, by doubling: `O(log n)` block copies
(`ByteArray.append` is a `memcpy`) instead of `n` single-byte pushes. -/
def zeroBytes (n : Nat) : ByteArray :=
  if n = 0 then ByteArray.empty
  else
    let h := zeroBytes (n / 2)
    if n % 2 = 0 then h ++ h else (h ++ h).push 0
termination_by n
decreasing_by omega

/-- Removes the marks of pass 2 of `rupConflictF` (byte `3` or `4` back to
`1` or `2`) from the listed variables. -/
def unmarkVars (asgn : ByteArray) : List Nat → ByteArray
  | [] => asgn
  | v :: vs => unmarkVars (asgn.set! v (asgnGet asgn v - 2)) vs

/-- One unit-propagation pass over `hs` in order from the empty assignment
of `n` variables: `true` iff it reaches a conflict (mirrors
`(propagateRound (Array.replicate n none) false hs).isNone`). -/
def rupConflictF (hs : Array FConstr) (n : Nat) : Bool := Id.run do
  let mut asgn : ByteArray := zeroBytes n
  for c in hs do
    let k := c.lits.size
    -- pass 1: active sum (literals not false) and the largest coefficient
    -- of an unassigned literal
    let mut act := 0
    let mut maxUn := 0
    for i in [:k] do
      let l := c.lits[i]!
      let x := asgnGet asgn (l / 2)
      let p := (l % 2).toUInt8
      if x != 2 - p then
        let a := c.coeffs[i]!
        act := act + a
        if x == 0 && a > maxUn then maxUn := a
    if act < c.degree then return true
    let slack := act - c.degree
    if maxUn > slack then
      -- pass 2: assign the forced literals in term order, marked (`p + 3`)
      let mut setVars : List Nat := []
      for i in [:k] do
        if c.coeffs[i]! > slack then
          let l := c.lits[i]!
          let v := l / 2
          let p := (l % 2).toUInt8
          let x := asgnGet asgn v
          if x == 0 then
            if v < asgn.size then
              asgn := asgn.set! v (p + 3)
              setVars := v :: setVars
          else if x == 4 - p then return true
      asgn := unmarkVars asgn setVars
  return false

/-- Value of variable `v` in a hash-map assignment (`0` unassigned). -/
@[inline] def hGet (asgn : Std.HashMap Nat UInt8) (v : Nat) : UInt8 := asgn.getD v 0

/-- `unmarkVars` for a hash-map assignment. -/
def unmarkVarsH (asgn : Std.HashMap Nat UInt8) : List Nat → Std.HashMap Nat UInt8
  | [] => asgn
  | v :: vs => unmarkVarsH (asgn.insert v (hGet asgn v - 2)) vs

/-- `rupConflictF` with the assignment in a hash map, whose size is the
number of assigned variables, not the largest variable `n`. -/
def rupConflictH (hs : Array FConstr) (n : Nat) : Bool := Id.run do
  let mut asgn : Std.HashMap Nat UInt8 := {}
  for c in hs do
    let k := c.lits.size
    let mut act := 0
    let mut maxUn := 0
    for i in [:k] do
      let l := c.lits[i]!
      let x := hGet asgn (l / 2)
      let p := (l % 2).toUInt8
      if x != 2 - p then
        let a := c.coeffs[i]!
        act := act + a
        if x == 0 && a > maxUn then maxUn := a
    if act < c.degree then return true
    let slack := act - c.degree
    if maxUn > slack then
      let mut setVars : List Nat := []
      for i in [:k] do
        if c.coeffs[i]! > slack then
          let l := c.lits[i]!
          let v := l / 2
          let p := (l % 2).toUInt8
          let x := hGet asgn v
          if x == 0 then
            if v < n then
              asgn := asgn.insert v (p + 3)
              setVars := v :: setVars
          else if x == 4 - p then return true
      asgn := unmarkVarsH asgn setVars
  return false

/-- Number of terms of the constraints. -/
def litCountF (hs : Array FConstr) : Nat := hs.foldl (fun s c => s + c.lits.size) 0

/-- The byte-array assignment of `rupConflictF` is used when `n`, one more
than the largest variable index of the hint constraints (`varBoundF`), is at
most `2^16` or at most `64` times the number of terms;
otherwise the hash-map assignment of `rupConflictH`, so that a step does not
allocate and clear `n` bytes for a few far-apart variables. -/
@[inline] def rupDense (hs : Array FConstr) (n : Nat) : Bool :=
  n ≤ 65536 || n ≤ 64 * litCountF hs

/-- Mirrors `resolveHints`: `none` if an id is not in the database. -/
def rupFHintConstrs (negConstr : FConstr) (hints : List PBCatcher.RupHint)
    (db : Std.HashMap Nat FConstr) : Option (Array FConstr) := Id.run do
  let mut arr : Array FConstr := Array.mkEmpty hints.length
  for h in hints do
    match h with
    | .negC => arr := arr.push negConstr
    | .id n => match db[n]? with
      | some c => arr := arr.push c
      | none => return none
  return some arr

/-- Mirrors `verifyRupBool` (`numVars` is unused). -/
def verifyFRupBool (negConstr : FConstr)
    (hints : List PBCatcher.RupHint) (db : Std.HashMap Nat FConstr)
    (_numVars : Nat) : Bool :=
  match rupFHintConstrs negConstr hints db with
  | none => false
  | some hs =>
    let n := varBoundF hs
    if rupDense hs n then rupConflictF hs n else rupConflictH hs n

/-! ### Step execution -/

def FBoolCheckState.fromConstrs (constrs : Array Constr)
    (numVars : Nat) (objective : Objective) (offset : Int := 0) :
    FBoolCheckState :=
  { db := constrs.foldl (fun (db, i) c =>
      (db.insert i (normalizeFConstr (toFConstr c)), i + 1)) ({}, 1) |>.1
    origConstrs := constrs
    objective := objective
    offset := offset
    curObj := objective
    curOffset := offset
    best := none
    bestWit := none
    chk := true
    hasObj := !objective.isEmpty
    coreOnly := false
    nextId := constrs.size + 1
    numVars := numVars
    formulaSize := constrs.size
    coreIds := (List.range constrs.size).foldl (fun s i => s.insert (i + 1)) {}
    s2c := false
    orders := []
    ord := none }

/-- Mirrors `allIds`. -/
def allIdsF (db : Std.HashMap Nat FConstr) : Std.HashSet Nat :=
  db.keys.foldl (fun s id => s.insert id) {}

/-- Mirrors `allCore`. -/
def allCoreF (s : FBoolCheckState) : Bool :=
  s.db.keys.all fun id => s.coreIds.contains id

/-- Mirrors `impliesSyntactic` on `fromFConstr S` and `fromFConstr T`: the
target's literals are looked up in a hash map (first occurrence, as
`coeffOf`). Like `impliesSyntactic`, it does not test the source's literals
for repetition: its only caller passes `normalizeFConstr S`, which decodes to
`normalizeConstr` of a constraint (`normalizeFConstr_eq'`), whose literals
are pairwise distinct (`normalizeConstr_nodup`). -/
def impliesSyntacticF (S T : FConstr) : Bool := Id.run do
  let B := T.degree
  if B == 0 then return true
  if S.coeffSum < S.degree then return true
  let mut tmap : Std.HashMap Nat Nat := {}
  for i in [:T.lits.size] do
    let l := T.lits[i]!
    if !tmap.contains l then tmap := tmap.insert l T.coeffs[i]!
  let mut cost := 0
  for i in [:S.lits.size] do
    let l := S.lits[i]!
    let sc := S.coeffs[i]!
    match tmap[l]? with
    | none => cost := cost + sc
    | some t => if t < sc && t < B then cost := cost + (sc - t)
  return decide (B + cost ≤ S.degree)

/-! ### Goal tests in linear time

The goal checks of `red`, checked `delc`, `dom` and `obju` call the verified
tests `trivialByPair` (a pairwise scan over the goal's terms) and
`impliesSyntactic` (a scan of the target per source term). Both are
quadratic in the length of the goal, which dominates the check of
certificates whose redundance goals have thousands of terms (an objective
bound over every item of a knapsack instance). The fast path uses the
equivalents below on long goals; each is proved equal to the verified test
(`IndexRefine.trivialByPairF_eq`, `IndexRefine.impliesSyntacticL_eq`), and
so are the goal tests built from them (`IndexRefine.hashGoalsCoveredF_eq`
and the other `_eq` lemmas there). -/

/-- Term count up to which `trivialByPairF` and `impliesSyntacticL` run the
verified quadratic test (cheaper than building a hash table). -/
def goalScanMaxLen : Nat := 16

/-- `trivialByPair` in linear expected time: the literal codes of the terms
with coefficient at least the degree go into a hash set; the goal is true by
a pair iff the complement of one of them is in the set. Short goals use
`trivialByPair` itself. -/
def trivialByPairF (G : Constr) : Bool :=
  if G.terms.length ≤ goalScanMaxLen then trivialByPair G
  else
    let big := (G.terms.filter fun t => decide (G.degree ≤ t.1)).map fun t => encLit t.2
    let s : Std.HashSet Nat := Std.HashSet.ofList big
    big.any fun c => s.contains (c ^^^ 1)

/-- The parallel-array form of a constraint without the block test of
`toFConstr` (block flag `0`, nothing known). -/
def rawFConstr (c : Constr) : FConstr :=
  let ts := c.terms.toArray
  ⟨ts.map (·.1), ts.map (encLit ·.2), c.degree, 0⟩

/-- `impliesSyntactic S T` through the hash-map test `impliesSyntacticF` when
both constraints are long, else the verified test itself. -/
def impliesSyntacticL (S T : Constr) : Bool :=
  if S.terms.length ≤ goalScanMaxLen || T.terms.length ≤ goalScanMaxLen then
    impliesSyntactic S T
  else impliesSyntacticF (rawFConstr S) (rawFConstr T)

/-- Mirrors `hashGoalsCovered` with the linear goal tests. -/
def hashGoalsCoveredF (subst : List (Nat × Sat.PB.SubstVal)) (C nC : Constr)
    (obj : Objective) (proved : List (String × Constr)) : Bool :=
  (let G1 := substGoal subst C
   trivialByPairF G1 ||
   proved.any (fun p => p.1 == "#1" && constrMatchNorm G1 p.2) ||
     impliesSyntacticL nC G1) &&
  (!Sat.PB.termsAffected subst obj ||
    (let G2 := objGoalConstr subst obj
     trivialByPairF G2 ||
     proved.any (fun p => p.1 == "#2" && constrMatchNorm G2 p.2) ||
       impliesSyntacticL nC G2))

/-- Mirrors `domHashCovered` with the linear goal tests. -/
def domHashCoveredF (nC : Constr)
    (proved : List (String × Constr × Option PBCatcher.ScopeKind))
    (gid : String) (G : Constr) : Bool :=
  trivialByPairF G ||
    proved.any (fun p => p.1 == gid && provLeqOk p.2.2 && constrMatchNorm G p.2.1) ||
    impliesSyntacticL nC G

/-- Mirrors `domOrderGoalsCovered`. -/
def domOrderGoalsCoveredF (nC : Constr)
    (proved : List (String × Constr × Option PBCatcher.ScopeKind)) :
    Nat → List Constr → Bool
  | _, [] => true
  | j, G :: gs => domHashCoveredF nC proved ("#" ++ toString j) G &&
      domOrderGoalsCoveredF nC proved (j + 1) gs

/-- Mirrors `domObjCovered`. -/
def domObjCoveredF (subst : List (Nat × Sat.PB.SubstVal)) (nC : Constr)
    (obj : Objective) (proved : List (String × Constr × Option PBCatcher.ScopeKind))
    (gid : String) : Bool :=
  !Sat.PB.termsAffected subst obj || domHashCoveredF nC proved gid (objGoalConstr subst obj)

/-- Mirrors `objuGoalCovered`. -/
def objuGoalCoveredF (gid : String) (G : Constr)
    (proved : List (String × Constr)) : Bool :=
  G.degree == 0 || trivialByPairF G ||
    proved.any fun p => p.1 == gid && constrMatchNorm G p.2

/-- Mirrors `checkSolutionVals`: the same literal conversion, with the valuation
`solValuation` stored as the hash set of the variables whose positive
literal is listed (a variable is true iff it is in the set). -/
def checkSolutionValsF (F : Array Constr) (obj curObj : Objective)
    (lits : List PBCatcher.OPBLit) : Option (Nat × Nat) :=
  match lits.mapM PBCatcher.opbLitToPB with
  | .error _ => none
  | .ok pl =>
    let trueVars : Std.HashSet Nat := pl.foldl (fun s l => match l with
      | .pos i => s.insert i
      | .neg _ => s) {}
    let val : Sat.PB.Literal → Nat := fun l => match l with
      | .pos i => if trueVars.contains i then 1 else 0
      | .neg i => if trueVars.contains i then 0 else 1
    let evalS (ts : List Sat.PB.Term) : Nat :=
      ts.foldl (fun acc (a, l) => acc + a * val l) 0
    if F.all (fun c => decide (c.degree ≤ evalS c.terms)) then
      some (evalS obj, evalS curObj)
    else none

/-- Mirrors `redGoalOf` (the goal database holds `FConstr`s). -/
def redGoalOfF (subst : List (Nat × Sat.PB.SubstVal)) (C : Constr)
    (obj : Objective) (goalDb : Std.HashMap Nat FConstr) (gid : String) :
    Option Constr :=
  if gid == "#1" then some (substGoal subst C)
  else if gid == "#2" then
    if obj.isEmpty then none else some (objGoalConstr subst obj)
  else if gid.startsWith "#" then none
  else match gid.toNat? with
    | some n => (goalDb[n]?).map fun c => substGoal subst (fromFConstr c)
    | none => none

/-! ### Database goals: indices

`dbGoalCovered` skips a constraint whose touched literals are all set true;
every other constraint contains a literal of a substituted variable, so the
candidates are enumerated from an index of variable occurrences instead of a
scan of the database. Its "already in the database" test (`constrInDB`,
`constrMatchNorm` against every normalized database constraint) becomes a
lookup of the goal's key in an index of normalized keys. Both indices live in
the state and grow lazily (`extendIdx`). -/

/-- Key of a normalized constraint: degree and terms sorted by literal code.
Two constraints have equal keys iff `constrMatchNorm` accepts them: its
comparator (variable, then positive before negative) is `<` on the literal
codes, and it compares the term lists after that sort. -/
def constrKey (c : Constr) : Nat × List (Nat × Nat) :=
  (c.degree, (c.terms.map fun t => (t.1, encLit t.2)).mergeSort fun a b => a.2 < b.2)

/-- Hash of one term (coefficient, literal code) for `hashKey`. -/
@[inline] def termHash (a code : Nat) : UInt64 :=
  let x := (code.toUInt64 * 0x9E3779B97F4A7C15) ^^^ (a.toUInt64 * 0xC2B2AE3D27D4EB4F)
  x ^^^ (x >>> 29)

/-- Index key of a constraint, computed in one pass without sorting: the
degree and the wrapping sum of the term hashes (independent of the term
order). Constraints that `constrMatchNorm` accepts have equal keys
(`IndexRefine.hashKey_eq_of_match`); the converse may fail, so every hit of
the key index is confirmed with `constrMatchNorm` (`inDbIdx`). -/
def hashKey (c : Constr) : Nat × List (Nat × Nat) :=
  (c.degree, [((c.terms.foldl (fun h t => h + termHash t.1 (encLit t.2)) 0).toNat, 0)])

/-- `hashKey (fromFConstr c)` on the parallel arrays, without building the
term list (`IndexRefine.hashKeyF_eq`). -/
def hashKeyF (c : FConstr) : Nat × List (Nat × Nat) := Id.run do
  let mut h : UInt64 := 0
  for i in [:c.coeffs.size] do
    h := h + termHash c.coeffs[i]! c.lits[i]!
  return (c.degree, [(h.toNat, 0)])

/-- Adds constraint `id` to the two indices. -/
def indexConstr (occ : Std.HashMap Nat (Array Nat))
    (nidx : Std.HashMap (Nat × List (Nat × Nat)) (Array Nat)) (id : Nat) (c : FConstr) :
    Std.HashMap Nat (Array Nat) × Std.HashMap (Nat × List (Nat × Nat)) (Array Nat) :=
  Id.run do
    let mut occ := occ
    for l in c.lits do
      occ := occ.alter (l / 2) fun o => match o with
        | none => some #[id]
        | some a => if a.size > 0 && a[a.size - 1]! == id then some a else some (a.push id)
    let key := hashKeyF (normalizeFConstr c)
    let nidx := nidx.alter key fun o => some ((o.getD #[]).push id)
    return (occ, nidx)

/-- Indexes the constraints of `db` not yet indexed: all of `db` when nothing
is indexed, else the ids from `idxUpTo` below `nextId` (every id of `db` is
below `nextId`). When the indexed ids outnumber the live constraints by more
than a factor of two the indices are rebuilt from `db`, which drops the
entries of deleted ids (amortized constant cost per constraint, memory
linear in the database). Called before a step reads the indices, on the
state the step continues from, so the work is done once per constraint. -/
def FBoolCheckState.extendIdx (st : FBoolCheckState) : FBoolCheckState := Id.run do
  if st.idxUpTo == st.nextId then return st
  let rebuild := st.idxUpTo == 0 || st.idxCount > 2 * st.db.size + 1024
  -- The two indices are taken out of `st` before they are updated, so that `st`
  -- no longer refers to them and every `alter`/`push` below works in place
  -- (otherwise each touched occurrence array is copied once per call).
  let occ0 := st.occIdx
  let nidx0 := st.normIdx
  let st := { st with occIdx := {}, normIdx := {} }
  let mut occ := if rebuild then {} else occ0
  let mut nidx := if rebuild then {} else nidx0
  let mut count := if rebuild then 0 else st.idxCount
  if rebuild then
    for (id, c) in st.db do
      let r := indexConstr occ nidx id c
      occ := r.1
      nidx := r.2
      count := count + 1
  else
    for id in [st.idxUpTo : st.nextId] do
      if let some c := st.db[id]? then
        let r := indexConstr occ nidx id c
        occ := r.1
        nidx := r.2
        count := count + 1
  return { st with occIdx := occ, normIdx := nidx, idxUpTo := st.nextId, idxCount := count }

/-- Mirrors `constrInDB nG lookupDb` for a normalized `nG` through the key
index (`nidx` covers `lookupDb`): some constraint filed under the goal's key
is present in `lookupDb` and matches the goal under `constrMatchNorm`, the
test of `constrInDB` (a key collision is therefore harmless). -/
def inDbIdx (nidx : Std.HashMap (Nat × List (Nat × Nat)) (Array Nat))
    (lookupDb : Std.HashMap Nat FConstr) (nG : Constr) : Bool :=
  match nidx[hashKey nG]? with
  | none => false
  | some ids => ids.any fun id => match lookupDb[id]? with
    | some c => constrMatchNorm nG (PBCatcher.normalizeConstr (fromFConstr c))
    | none => false

/-- Mirrors the database-goal part of `checkRedundance`
(`goalDb.toList.all (dbGoalCovered ... lookupDb ...)`), the goal database
being the constraints of `goalDb` whose id satisfies `goalOk` (the core
under `strengthening_to_core`). The candidates are the goal constraints
containing a substituted variable (`occ` covers `goalDb`); each is skipped
when its touched literals are all set true, else checked as
`dbGoalCovered`, with `inDbIdx` for the database test. -/
def dbGoalsCoveredF (subst : List (Nat × Sat.PB.SubstVal)) (nC : Constr)
    (goalDb lookupDb : Std.HashMap Nat FConstr) (goalOk : Nat → Bool)
    (occ : Std.HashMap Nat (Array Nat))
    (nidx : Std.HashMap (Nat × List (Nat × Nat)) (Array Nat))
    (proved : List (String × Constr)) : Bool := Id.run do
  -- first binding wins, as `lookupSubst`
  let substMap : Std.HashMap Nat Sat.PB.SubstVal :=
    subst.foldl (fun m (v, sv) => if m.contains v then m else m.insert v sv) {}
  let mut seen : Std.HashSet Nat := {}
  for (v, _) in subst do
    for id in occ.getD v #[] do
      if seen.contains id then continue
      seen := seen.insert id
      if !goalOk id then continue
      match goalDb[id]? with
      | none => continue
      | some c =>
        let mut allTrue := true
        for l in c.lits do
          let ok := match substMap[l / 2]? with
            | none => true
            | some .one => l % 2 == 0
            | some .zero => l % 2 == 1
            | some _ => false
          if !ok then
            allTrue := false
            break
        if allTrue then continue
        let D := fromFConstr c
        let G := substGoal subst D
        let ok := trivialByPairF G ||
          impliesSyntacticL (PBCatcher.normalizeConstr D) G ||
           impliesSyntacticL nC G ||
          proved.any (fun p => !p.1.startsWith "#" && constrMatchNorm G p.2) ||
          inDbIdx nidx lookupDb (PBCatcher.normalizeConstr G)
        if !ok then return false
  return true

/-! ### Subproofs on the live database

The verified checker runs a subproof (`pbc`, a `proofgoal` of `red`/`dom`)
on a copy of the database and continues with the database it had before.
The fast checker runs it on the database itself and erases afterwards the
ids the subproof used (`eraseIds`), which restores the database: every id of
the database is below the id counter (`IndexRefine.IdxInvC.db_lt`), and the
subproof leaves the constraints with smaller ids unchanged when each of its
steps passes `frameStep` (`IndexRefine.execFStepsFuel_frame`). Inside a
subproof a step other than `pol`, `rup`, `ia`, `pbc` is rejected: in a `pbc`
or `proofgoal` body before the body runs (`innerStepForbidden`), among the
items of a `red` or `dom` subproof or of a scope when the item is reached (an
item list with a step that fails the frame test runs on a copy of the
database until then). -/

/-- Erases the `k` ids `lo, lo + 1, …, lo + k - 1` from `db`. -/
def eraseIds : Std.HashMap Nat FConstr → Nat → Nat → Std.HashMap Nat FConstr
  | db, _, 0 => db
  | db, lo, k + 1 => eraseIds (db.erase lo) (lo + 1) k

/-- A subproof step that leaves every constraint with an id below `b`
unchanged: a derivation (`pol`, `rup`, `ia`, or a `pbc`, which restores the
database itself) or a `deld` of ids from `b` on. -/
def frameStep (b : Nat) : PBCatcher.ProofStep → Bool
  | .pol _ | .rup _ _ | .ia _ _ | .pbc _ _ _ => true
  -- no accepted certificate reaches this arm: `deld` in a subproof is rejected
  | .deld ids => ids.all fun id => decide (b ≤ id)
  | _ => false

/-- An item of a subproof scope that leaves every constraint with an id
below `b` unchanged: a `proofgoal` (which restores the database itself) or a
step that passes `frameStep b`. -/
def frameItem (b : Nat) : PBCatcher.ProofStep → Bool
  | .proofgoal _ _ _ => true
  | s => frameStep b s

/-- An item of a subproof with scopes (`processFScopedItems`) that leaves
every constraint with an id below `b` unchanged: a scope (which restores the
database itself) or an item that passes `frameItem b`. -/
def frameScoped (b : Nat) : PBCatcher.ProofStep → Bool
  | .scope _ _ => true
  | s => frameItem b s

/-! The goals of a `red`/`dom` subproof are looked up before the subproof
runs (`goalTable`): a goal function that reads the database would keep a
reference to it and force a copy at the first insertion. -/

/-- The goal id of a `proofgoal` item. -/
def proofGoalId? : PBCatcher.ProofStep → Option String
  | .proofgoal gid _ _ => some gid
  | _ => none

/-- The goal ids of an item of a subproof: its own, or those of the proof
goals of a scope. -/
def scopeGoalIds : PBCatcher.ProofStep → List String
  | .proofgoal gid _ _ => [gid]
  | .scope _ its => its.toList.filterMap proofGoalId?
  | _ => []

/-- `goalOf` on the goal ids of `items`. -/
def goalTable (goalOf : String → Option Constr) (items : List PBCatcher.ProofStep) :
    Std.HashMap String (Option Constr) :=
  (items.flatMap scopeGoalIds).foldl (fun m gid => m.insert gid (goalOf gid)) {}

/-- The goal function of a table (`none` for an id not in it). -/
def tableGoalOf (tbl : Std.HashMap String (Option Constr)) (gid : String) : Option Constr :=
  (tbl[gid]?).getD none

/-- Mirrors `processRedItems`. -/
def processFRedItems
    (execFn : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState)
    (goalOf : String → Option Constr) :
    FBoolCheckState → List PBCatcher.ProofStep → List (String × Constr) →
      Option (FBoolCheckState × List (String × Constr))
  | st, [], proved => some (st, proved)
  | st, item :: rest, proved =>
    match item with
    | .proofgoal gid steps (some h) =>
      if steps.any innerStepForbidden then none else
      match goalOf gid with
      | none => none
      | some G =>
        let n0 := st.nextId
        if steps.all (frameStep n0) then
          -- on the database itself (`eraseIds`)
          let db := st.db
          let st := { st with db := {} }
          match execFn { st with db := db.insert n0 (toFConstr (negTriv G)), nextId := n0 + 1 }
              steps.toList with
          | none => none
          | some fin =>
            match fin.db[h]? with
            | some c =>
              if c.isContra then
                let f := fin.nextId
                processFRedItems execFn goalOf
                  { st with db := eraseIds fin.db n0 (f - n0), nextId := f } rest
                  ((gid, G) :: proved)
              else none
            | none => none
        else
        let sub := { st with
          db := st.db.insert st.nextId (toFConstr (negTriv G))
          nextId := st.nextId + 1 }
        match execFn sub steps.toList with
        | none => none
        | some fin =>
          match fin.db[h]? with
          | some c =>
            if c.isContra then
              processFRedItems execFn goalOf { st with nextId := fin.nextId } rest
                ((gid, G) :: proved)
            else none
          | none => none
    | _ =>
      if isLStep item then
        match execFn st [item] with
        | some st' => processFRedItems execFn goalOf st' rest proved
        | none => none
      else none

/-- Mirrors `checkRedundance` with goal and lookup database `st0.db` (every
caller passes the database of the state for both). Returns the id after the
subproof and a database that agrees with `st0.db` id by id when every id of
`st0.db` is below `st0.nextId` (`IndexRefine.RedSpec`): when every item passes
`frameItem`, the subproof runs on `st0.db` itself and the database is restored
by `eraseIds`, otherwise the subproof runs on a copy. -/
def checkFRedundance
    (execFn : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState)
    (st0 : FBoolCheckState) (goalOk : Nat → Bool)
    (subst : List (Nat × Sat.PB.SubstVal)) (C : Constr)
    (items : List PBCatcher.ProofStep) (qedHint : Option Nat) :
    Option (Nat × Std.HashMap Nat FConstr) :=
  let nC := rupNegate C
  let n0 := st0.nextId
  let curObj := st0.curObj
  let occ := st0.occIdx
  let nidx := st0.normIdx
  let goalOf := tableGoalOf (goalTable (redGoalOfF subst C curObj st0.db) items)
  if items.all (frameItem n0) then
    -- on the database itself: `st0` gives up its reference first
    let db := st0.db
    let st0 := { st0 with db := {} }
    match processFRedItems execFn goalOf
        { st0 with db := db.insert n0 (rupNegateF (toFConstr C)), nextId := n0 + 1 } items [] with
    | none => none
    | some (fin, proved) =>
      let f := fin.nextId
      match qedHint with
      | some cid =>
        match fin.db[cid]? with
        | some c => if c.isContra then some (f, eraseIds fin.db n0 (f - n0)) else none
        | none => none
      | none =>
        let X := eraseIds fin.db n0 (f - n0)
        if hashGoalsCoveredF subst C nC curObj proved &&
            dbGoalsCoveredF subst nC X X goalOk occ nidx proved then some (f, X)
        else none
  else
  let st1 := { st0 with
    db := st0.db.insert n0 (rupNegateF (toFConstr C))
    nextId := n0 + 1 }
  match processFRedItems execFn goalOf st1 items [] with
  | none => none
  | some (fin, proved) =>
    let ok := match qedHint with
      | some cid => match fin.db[cid]? with
        | some c => c.isContra
        | none => false
      | none =>
        hashGoalsCoveredF subst C nC curObj proved &&
        dbGoalsCoveredF subst nC st0.db st0.db goalOk occ nidx proved
    if ok then some (fin.nextId, st0.db) else none

/-- Mirrors `insertAll`. -/
def insertAllF : Std.HashMap Nat FConstr → Nat → List Constr → Std.HashMap Nat FConstr
  | db, _, [] => db
  | db, i, c :: cs => insertAllF (db.insert i (toFConstr c)) (i + 1) cs

/-- Mirrors `processGoalItems`. -/
def processFGoalItems
    (execFn : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState)
    (goalOf : String → Option Constr) (strictId : String → Bool)
    (strictPrem : List Constr) (cur : Option PBCatcher.ScopeKind) :
    FBoolCheckState → List PBCatcher.ProofStep →
      List (String × Constr × Option PBCatcher.ScopeKind) → List (Option PBCatcher.ScopeKind) →
      Option (FBoolCheckState × List (String × Constr × Option PBCatcher.ScopeKind) ×
        List (Option PBCatcher.ScopeKind))
  | st, [], proved, contras => some (st, proved, contras)
  | st, item :: rest, proved, contras =>
    match item with
    | .proofgoal gid steps (some h) =>
      if steps.any innerStepForbidden then none else
      let n0 := st.nextId
      if strictId gid then
        if steps.all (frameStep n0) then
          -- on the database itself (`eraseIds`)
          let db := st.db
          let st := { st with db := {} }
          match execFn { st with
              db := insertAllF db n0 strictPrem
              nextId := n0 + strictPrem.length } steps.toList with
          | none => none
          | some fin =>
            match fin.db[h]? with
            | some c =>
              if c.isContra then
                let f := fin.nextId
                processFGoalItems execFn goalOf strictId strictPrem cur
                  { st with db := eraseIds fin.db n0 (f - n0), nextId := f } rest proved
                  (cur :: contras)
              else none
            | none => none
        else
        match execFn { st with
            db := insertAllF st.db st.nextId strictPrem
            nextId := st.nextId + strictPrem.length } steps.toList with
        | none => none
        | some fin =>
          match fin.db[h]? with
          | some c =>
            if c.isContra then
              processFGoalItems execFn goalOf strictId strictPrem cur
                { st with nextId := fin.nextId } rest proved (cur :: contras)
            else none
          | none => none
      else
      match goalOf gid with
      | none => none
      | some G =>
        if steps.all (frameStep n0) then
          -- on the database itself (`eraseIds`)
          let db := st.db
          let st := { st with db := {} }
          match execFn { st with db := db.insert n0 (toFConstr (negTriv G)), nextId := n0 + 1 }
              steps.toList with
          | none => none
          | some fin =>
            match fin.db[h]? with
            | some c =>
              if c.isContra then
                let f := fin.nextId
                processFGoalItems execFn goalOf strictId strictPrem cur
                  { st with db := eraseIds fin.db n0 (f - n0), nextId := f } rest
                  ((gid, G, cur) :: proved) contras
              else none
            | none => none
        else
        match execFn { st with
            db := st.db.insert st.nextId (toFConstr (negTriv G))
            nextId := st.nextId + 1 } steps.toList with
        | none => none
        | some fin =>
          match fin.db[h]? with
          | some c =>
            if c.isContra then
              processFGoalItems execFn goalOf strictId strictPrem cur
                { st with nextId := fin.nextId } rest ((gid, G, cur) :: proved) contras
            else none
          | none => none
    | _ =>
      if isLStep item then
        match execFn st [item] with
        | some st' => processFGoalItems execFn goalOf strictId strictPrem cur st' rest
            proved contras
        | none => none
      else none

/-- Mirrors `processScopedItems`. -/
def processFScopedItems
    (execFn : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState)
    (goalOf : String → Option Constr) (strictId : String → Bool)
    (strictPrem : List Constr) (scopePrem : PBCatcher.ScopeKind → Option (List Constr)) :
    FBoolCheckState → List PBCatcher.ProofStep →
      List (String × Constr × Option PBCatcher.ScopeKind) → List (Option PBCatcher.ScopeKind) →
      Option (FBoolCheckState × List (String × Constr × Option PBCatcher.ScopeKind) ×
        List (Option PBCatcher.ScopeKind))
  | st, [], proved, contras => some (st, proved, contras)
  | st, item :: rest, proved, contras =>
    match item with
    | .scope kind items =>
      match scopePrem kind with
      | none => none
      | some prem =>
        let n0 := st.nextId
        if items.all (frameItem n0) then
          -- on the database itself (`eraseIds`)
          let db := st.db
          let st := { st with db := {} }
          match processFGoalItems execFn goalOf strictId strictPrem (some kind)
              { st with
                db := insertAllF db n0 prem
                nextId := n0 + prem.length } items.toList proved contras with
          | none => none
          | some (fin, proved', contras') =>
            let f := fin.nextId
            processFScopedItems execFn goalOf strictId strictPrem scopePrem
              { st with db := eraseIds fin.db n0 (f - n0), nextId := f } rest proved' contras'
        else
        match processFGoalItems execFn goalOf strictId strictPrem (some kind)
            { st with
              db := insertAllF st.db st.nextId prem
              nextId := st.nextId + prem.length } items.toList proved contras with
        | none => none
        | some (fin, proved', contras') =>
          processFScopedItems execFn goalOf strictId strictPrem scopePrem
            { st with nextId := fin.nextId } rest proved' contras'
    | _ =>
      match processFGoalItems execFn goalOf strictId strictPrem none st [item]
          proved contras with
      | none => none
      | some (st', proved', contras') =>
        processFScopedItems execFn goalOf strictId strictPrem scopePrem st' rest
          proved' contras'

/-- Mirrors `domFresh`: the database part (no constraint of `db` contains an
aux variable) is answered by the occurrence index `occ`, which covers `db`:
no aux variable has an indexed constraint present in `db`. -/
def domFreshF (A : List Nat) (occ : Std.HashMap Nat (Array Nat))
    (db : Std.HashMap Nat FConstr) (nc : Constr)
    (obj : Objective) (subst : List (Nat × Sat.PB.SubstVal)) : Bool :=
  (A.all fun a => (occ.getD a #[]).all fun id => !db.contains id) &&
    termsAuxFree A nc.terms && termsAuxFree A obj && substAuxFree A subst

/-- Mirrors `checkRedOrder` with goal and lookup database `st0.db`, as
`checkFRedundance`; `fresh` is the result of the aux freshness test where
`checkRedOrder` runs it (`checkFRedAny`). -/
def checkFRedOrder
    (execFn : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState)
    (st0 : FBoolCheckState) (O : Sat.PB.Dominance.OrderData) (z : List Sat.PB.Literal)
    (fresh : Bool) (goalOk : Nat → Bool)
    (subst : List (Nat × Sat.PB.SubstVal)) (C : Constr)
    (items : List PBCatcher.ProofStep) (qedHint : Option Nat) :
    Option (Nat × Std.HashMap Nat FConstr) :=
  if qedHint.isNone && (hasScope items || !untouchedOrder z subst) && !fresh then
    none
  else
  let nC := rupNegate C
  let n0 := st0.nextId
  let curObj := st0.curObj
  let occ := st0.occIdx
  let nidx := st0.normIdx
  let sp : PBCatcher.ScopeKind → Option (List Constr) :=
    if hasScope items then redScopePrem O z subst else fun _ => none
  let goalOf := tableGoalOf
    (goalTable (redOrdGoalOf O z subst C curObj fun n => (st0.db[n]?).map fromFConstr) items)
  let covered (X : Std.HashMap Nat FConstr) (proved : List (String × Constr × Option PBCatcher.ScopeKind)) :
      Bool :=
    domHashCoveredF nC proved "#1" (substGoal subst C) &&
      (untouchedOrder z subst ||
        domOrderGoalsCoveredF nC proved 2
          (O.defs.map (substGoal (Sat.PB.Dominance.sigmaLeq O z subst)))) &&
      domObjCoveredF subst nC curObj proved ("#" ++ toString (O.defs.length + 2)) &&
      dbGoalsCoveredF subst nC X X goalOk occ nidx (leqProved proved)
  if items.all (frameScoped n0) then
    -- on the database itself: `st0` gives up its reference first
    let db := st0.db
    let st0 := { st0 with db := {} }
    match processFScopedItems execFn goalOf (fun _ => false) [] sp
        { st0 with db := db.insert n0 (rupNegateF (toFConstr C)), nextId := n0 + 1 }
        items [] [] with
    | none => none
    | some (fin, proved, _) =>
      let f := fin.nextId
      match qedHint with
      | some cid =>
        match fin.db[cid]? with
        | some c => if c.isContra then some (f, eraseIds fin.db n0 (f - n0)) else none
        | none => none
      | none =>
        let X := eraseIds fin.db n0 (f - n0)
        if covered X proved then some (f, X) else none
  else
  let st1 := { st0 with
    db := st0.db.insert n0 (rupNegateF (toFConstr C))
    nextId := n0 + 1 }
  match processFScopedItems execFn goalOf (fun _ => false) [] sp st1 items [] [] with
  | none => none
  | some (fin, proved, _) =>
    let ok := match qedHint with
      | some cid => match fin.db[cid]? with
        | some c => c.isContra
        | none => false
      | none => covered st0.db proved
    if ok then some (fin.nextId, st0.db) else none

/-- Mirrors `checkRedAny`; the freshness test of `checkRedOrder` reads
`freshDb` (`none`: `st0.db`). -/
def checkFRedAny
    (execFn : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState)
    (st0 : FBoolCheckState) (ord : Option (Sat.PB.Dominance.OrderData × List Sat.PB.Literal))
    (freshDb : Option (Std.HashMap Nat FConstr)) (goalOk : Nat → Bool)
    (subst : List (Nat × Sat.PB.SubstVal)) (C : Constr)
    (items : List PBCatcher.ProofStep) (qedHint : Option Nat) :
    Option (Nat × Std.HashMap Nat FConstr) :=
  match ord with
  | none => checkFRedundance execFn st0 goalOk subst C items qedHint
  | some (O, z) =>
    let fresh :=
      if qedHint.isNone && (hasScope items || !untouchedOrder z subst) then
        domFreshF O.aux st0.occIdx (freshDb.getD st0.db) (PBCatcher.normalizeConstr C)
          st0.curObj subst
      else true
    checkFRedOrder execFn st0 O z fresh goalOk subst C items qedHint

/-- Mirrors `redStep`. -/
def redFStep
    (execFn : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState)
    (state : FBoolCheckState) (constr : PBCatcher.OPBConstr)
    (substPairs : List (String × String)) (items : List PBCatcher.ProofStep)
    (qedHint : Option Nat) : Option FBoolCheckState :=
  match PBCatcher.opbConstrToPB constr with
  | .error _ => none
  | .ok C =>
    match PBCatcher.parseSubstPairs substPairs state.numVars with
    | .error _ => none
    | .ok subst =>
      -- with `qed : id` neither the database goals nor the freshness test read the indices
      let state := if qedHint.isNone then state.extendIdx else state
      let core := state.coreIds
      let goalOk : Nat → Bool :=
        if state.s2c then fun id => core.contains id else fun _ => true
      -- the check takes the database and returns it (restored)
      let db := state.db
      let state := { state with db := {} }
      match checkFRedAny execFn { state with db := db } state.ord none goalOk subst C
          items qedHint with
      | none => none
      | some (fid, X) =>
        some { state with
          db := X.insert fid (normalizeFConstr (toFConstr C))
          nextId := fid + 1
          coreIds := if state.s2c then state.coreIds.insert fid else state.coreIds }

/-- Mirrors `objuStep` (the core database holds `FConstr`s). -/
def objuFStep
    (execFn : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState)
    (state : FBoolCheckState) (kind : PBCatcher.ObjUpdateKind)
    (pobj : PBCatcher.ProofObjective) (items : List PBCatcher.ProofStep)
    (qedHint : Option Nat) : Option FBoolCheckState :=
  if !state.hasObj || qedHint.isSome then none else
  match proofObjToPB pobj with
  | .error _ => none
  | .ok po =>
    let nw := objuNew kind state.curObj state.curOffset po.1 po.2
    let G1 := PBCatcher.normalizeConstr
      (objGeqConstr nw.1 nw.2 state.curObj state.curOffset)
    let G2 := PBCatcher.normalizeConstr
      (objGeqConstr state.curObj state.curOffset nw.1 nw.2)
    let coreDb := state.db.filter fun id _ => state.coreIds.contains id
    match processFRedItems execFn (objuGoalOf G1 G2)
        { state with db := coreDb, coreOnly := true } items [] with
    | none => none
    | some (fin, proved) =>
      if objuGoalCoveredF "#1" G1 proved && objuGoalCoveredF "#2" G2 proved then
        some { state with curObj := nw.1, curOffset := nw.2, nextId := fin.nextId }
      else none

/-- A `rup` hint that reads a core constraint (`core`) or one derived in the
subproof (an id from `b` on). -/
def viewHint (core : Std.HashSet Nat) (b : Nat) : PBCatcher.RupHint → Bool
  | .negC => true
  | .id n => core.contains n || decide (b ≤ n)

/-- A checked-deletion subproof that reads only core constraints and its own
(`rup` steps whose hints pass `viewHint`, closed by `qed : cid` with `cid`
derived in the subproof, from id `b` on). On the database it gives the same
result as on the core of the database: the same id
(`StepRefine.checkFRedAny_view`), and the returned database is the database
restored (`IndexRefine.RedSpec`), so the core need not be built. -/
def delcViewOk (core : Std.HashSet Nat) (b : Nat) (items : List PBCatcher.ProofStep)
    (qedHint : Option Nat) : Bool :=
  (match qedHint with
    | some cid => decide (b ≤ cid)
    | none => false) &&
  items.all fun it => match it with
    | .rup _ hints => hints.all (viewHint core b)
    | _ => false

/-- Mirrors `delcCheckedStep`. -/
def delcCheckedFStep
    (execFn : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState)
    (state : FBoolCheckState) (ids : List Nat)
    (substPairs : List (String × String))
    (sub : Option (Array PBCatcher.ProofStep × Option Nat)) :
    Option FBoolCheckState :=
  match ids, sub with
  | [did], some (items, qedHint) =>
    match PBCatcher.parseSubstPairs substPairs state.numVars with
    | .error _ => none
    | .ok subst =>
      if state.s2c && qedHint.isNone then none
      else if !state.coreIds.contains did then none
      else match state.db[did]? with
        | none => none
        | some D =>
          let state := if qedHint.isNone then state.extendIdx else state
          -- `state` gives up its database and core set first, so that both
          -- erasures work in place
          let db := state.db
          let core := state.coreIds
          let state := { state with db := {}, coreIds := {} }
          let rest := db.erase did
          let core' := core.erase did
          if delcViewOk core' state.nextId items.toList qedHint then
            -- the subproof reads only core constraints and its own: it runs on the
            -- database itself as on the core (`delcViewOk`)
            match checkFRedAny execFn
                { state with db := rest, coreIds := core', coreOnly := true } state.ord
                none (fun _ => true) subst
                (fromFConstr D) items.toList qedHint with
            | none => none
            | some (fid, X) =>
              some { state with db := X, coreIds := core', nextId := fid }
          else
          -- the subproof runs on the core (a new map)
          let coreDb := rest.filter fun id _ => core'.contains id
          match checkFRedAny execFn
              { state with db := coreDb, coreIds := core', coreOnly := true } state.ord
              (some rest) (fun _ => true) subst
              (fromFConstr D) items.toList qedHint with
          | none => none
          | some (fid, _) =>
            some { state with db := rest, coreIds := core', nextId := fid }
  | _, _ => none

/-- Mirrors the core-goal part of `checkDominance`
(`goalDb.toList.all (dbGoalCoveredDom ...)`), as `dbGoalsCoveredF`; the
goal database (the core) is the constraints of `goalDb` whose id satisfies
`goalOk`, also for the provenance test (`idInDb`). -/
def dbGoalsCoveredDomF (subst : List (Nat × Sat.PB.SubstVal)) (nC : Constr)
    (goalDb lookupDb : Std.HashMap Nat FConstr) (goalOk : Nat → Bool)
    (occ : Std.HashMap Nat (Array Nat))
    (nidx : Std.HashMap (Nat × List (Nat × Nat)) (Array Nat))
    (proved : List (String × Constr × Option PBCatcher.ScopeKind)) : Bool := Id.run do
  -- first binding wins, as `lookupSubst`
  let substMap : Std.HashMap Nat Sat.PB.SubstVal :=
    subst.foldl (fun m (v, sv) => if m.contains v then m else m.insert v sv) {}
  let mut seen : Std.HashSet Nat := {}
  for (v, _) in subst do
    for id in occ.getD v #[] do
      if seen.contains id then continue
      seen := seen.insert id
      if !goalOk id then continue
      match goalDb[id]? with
      | none => continue
      | some c =>
        let mut allTrue := true
        for l in c.lits do
          let ok := match substMap[l / 2]? with
            | none => true
            | some .one => l % 2 == 0
            | some .zero => l % 2 == 1
            | some _ => false
          if !ok then
            allTrue := false
            break
        if allTrue then continue
        let D := fromFConstr c
        let G := substGoal subst D
        let ok := trivialByPairF G ||
          impliesSyntacticL (PBCatcher.normalizeConstr D) G ||
           impliesSyntacticL nC G ||
          proved.any (fun p => provLeqOk p.2.2 &&
            (!p.1.startsWith "#" && match p.1.toNat? with
              | some n => goalDb.contains n && goalOk n
              | none => false) &&
            constrMatchNorm G p.2.1) ||
          inDbIdx nidx lookupDb (PBCatcher.normalizeConstr G)
        if !ok then return false
  return true

/-- Mirrors `checkDominance`. Returns the id after the subproof and a
database that agrees with `st0.db` id by id when every id of `st0.db` is
below `st0.nextId` (`IndexRefine.RedSpec`), as `checkFRedundance` (the
subproof runs on `st0.db` itself when every item passes `frameScoped`). -/
def checkFDominance
    (execFn : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState)
    (st0 : FBoolCheckState) (O : Sat.PB.Dominance.OrderData) (z : List Sat.PB.Literal)
    (subst : List (Nat × Sat.PB.SubstVal)) (C : Constr)
    (items : List PBCatcher.ProofStep) (qedHint : Option Nat) :
    Option (Nat × Std.HashMap Nat FConstr) :=
  let nC := rupNegate C
  let n0 := st0.nextId
  let k := O.defs.length
  let curObj := st0.curObj
  let occ := st0.occIdx
  let nidx := st0.normIdx
  let core := st0.coreIds
  let goalOf := tableGoalOf
    (goalTable (domGoalOf O z subst curObj fun n => (st0.db[n]?).map fromFConstr) items)
  let covered (X : Std.HashMap Nat FConstr) (proved : List (String × Constr × Option PBCatcher.ScopeKind))
      (contras : List (Option PBCatcher.ScopeKind)) : Bool :=
    domOrderGoalsCoveredF nC proved 1
        (O.defs.map (substGoal (Sat.PB.Dominance.sigmaLeq O z subst))) &&
      contras.any provGeqOk &&
      domObjCoveredF subst nC curObj proved ("#" ++ toString (k + 2)) &&
      dbGoalsCoveredDomF subst nC X X (fun id => core.contains id) occ nidx proved
  if items.all (frameScoped n0) then
    -- on the database itself: `st0` gives up its reference first
    let db := st0.db
    let st0 := { st0 with db := {} }
    match processFScopedItems execFn goalOf
        (domStrictId k) (O.defs.map (substGoal (Sat.PB.Dominance.sigmaGeq O z subst)))
        (domScopePrem O z subst)
        { st0 with db := db.insert n0 (rupNegateF (toFConstr C)), nextId := n0 + 1 }
        items [] [] with
    | none => none
    | some (fin, proved, contras) =>
      let f := fin.nextId
      match qedHint with
      | some cid =>
        match fin.db[cid]? with
        | some c => if c.isContra then some (f, eraseIds fin.db n0 (f - n0)) else none
        | none => none
      | none =>
        let X := eraseIds fin.db n0 (f - n0)
        if covered X proved contras then some (f, X) else none
  else
  let st1 := { st0 with
    db := st0.db.insert n0 (rupNegateF (toFConstr C))
    nextId := n0 + 1 }
  match processFScopedItems execFn goalOf
      (domStrictId k) (O.defs.map (substGoal (Sat.PB.Dominance.sigmaGeq O z subst)))
      (domScopePrem O z subst) st1 items [] [] with
  | none => none
  | some (fin, proved, contras) =>
    let ok := match qedHint with
      | some cid => match fin.db[cid]? with
        | some c => c.isContra
        | none => false
      | none => covered st0.db proved contras
    if ok then some (fin.nextId, st0.db) else none

/-- Mirrors `domStep`. -/
def domFStep
    (execFn : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState)
    (state : FBoolCheckState) (constr : PBCatcher.OPBConstr)
    (substPairs : List (String × String)) (items : List PBCatcher.ProofStep)
    (qedHint : Option Nat) : Option FBoolCheckState :=
  match state.ord with
  | none => none
  | some (O, z) =>
    match PBCatcher.opbConstrToPB constr with
    | .error _ => none
    | .ok C =>
      match PBCatcher.parseSubstPairs substPairs state.numVars with
      | .error _ => none
      | .ok subst =>
        let state := state.extendIdx
        if !domFreshF O.aux state.occIdx state.db (PBCatcher.normalizeConstr C) state.curObj
            subst then
          none
        else
        -- the check takes the database and returns it (restored)
        let db := state.db
        let state := { state with db := {} }
        match checkFDominance execFn { state with db := db } O z subst C items qedHint with
        | none => none
        | some (fid, X) =>
          some { state with
            db := X.insert fid (normalizeFConstr (toFConstr C))
            nextId := fid + 1
            coreIds := if state.s2c then state.coreIds.insert fid else state.coreIds }

/-- Mirrors `mkDBRec`. -/
def mkFDBRec : List Constr → Nat → Std.HashMap Nat FConstr
  | [], _ => {}
  | c :: rest, i => (mkFDBRec rest (i + 1)).insert i (toFConstr c)

/-- Mirrors `BoolCheckState.withLocalDb`. -/
def FBoolCheckState.withLocalDb (state : FBoolCheckState)
    (db : Std.HashMap Nat FConstr) (nextId : Nat) : FBoolCheckState :=
  { state with
    db := db
    nextId := nextId
    coreIds := {}
    coreOnly := false
    curObj := []
    curOffset := 0
    ord := none
    s2c := false
    occIdx := {}
    normIdx := {}
    idxUpTo := 0
    idxCount := 0 }

/-- Mirrors `checkSpecChain`. -/
def checkSpecChainF
    (execFn : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState)
    (aux : List Nat) :
    FBoolCheckState → List PBCatcher.ProofStep →
      Option (List (Constr × List (Nat × Sat.PB.SubstVal)))
  | _, [] => some []
  | st, item :: rest =>
    match specRedOf item with
    | none => none
    | some (constr, pairs, items, qedHint) =>
      match PBCatcher.opbConstrToPB constr with
      | .error _ => none
      | .ok C =>
        match PBCatcher.parseSubstPairs pairs st.numVars with
        | .error _ => none
        | .ok subst =>
          if !(subst.all fun p => decide (p.1 ∈ aux)) then none
          else
          let st := if qedHint.isNone then st.extendIdx else st
          -- the check takes the database and returns it (restored)
          let db := st.db
          let st := { st with db := {} }
          match checkFRedundance execFn { st with db := db } (fun _ => true) subst C items
              qedHint with
            | none => none
            | some (fid, X) =>
              match checkSpecChainF execFn aux
                  { st with db := X.insert fid (normalizeFConstr (toFConstr C))
                            nextId := fid + 1 } rest with
              | none => none
              | some steps => some ((PBCatcher.normalizeConstr C, subst) :: steps)

/-- Mirrors `checkOrderProof`. -/
def checkOrderProofF
    (execFn : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState)
    (state : FBoolCheckState) (start : Nat) (prem goals : List Constr)
    (items : List PBCatcher.ProofStep) : Option Nat :=
  match processFRedItems execFn (hashGoalOf goals)
      (state.withLocalDb (mkFDBRec prem start) (start + prem.length)) items [] with
  | none => none
  | some (fin, proved) =>
    if hashGoalsAllCovered proved 1 goals then some fin.nextId else none

/-- Mirrors `defOrderStep`. -/
def defOrderFStep
    (execFn : FBoolCheckState → List PBCatcher.ProofStep → Option FBoolCheckState)
    (state : FBoolCheckState) (od : PBCatcher.OrderDef PBCatcher.ProofStep) :
    Option FBoolCheckState :=
  match od.transitivity, od.reflexivity with
  | some t, some refl =>
    match od.defConstrs.mapM PBCatcher.opbConstrToPB with
    | .error _ => none
    | .ok defs0 =>
      match checkSpecChainF execFn od.aux (state.withLocalDb {} 1)
          (od.spec.getD #[]).toList with
      | none => none
      | some steps =>
        let O : Sat.PB.Dominance.OrderData :=
          { left := od.left, right := od.right, aux := od.aux,
            spec := steps.map Prod.fst, defs := defs0.map PBCatcher.normalizeConstr }
        if !orderWellFormed O ||
            !transFresh O t.freshRight t.freshAux1 t.freshAux2 then none
        else
          match checkOrderProofF execFn state 1
              (transPremises O t.freshRight t.freshAux1 t.freshAux2)
              (transGoals O t.freshRight t.freshAux2) t.proof.toList with
          | none => none
          | some tid =>
            match checkOrderProofF execFn state tid (reflPremises O) (reflGoals O)
                refl.toList with
            | none => none
            | some _ => some { state with orders := (od.name, O) :: state.orders }
  | _, _ => none

/-- Mirrors `loadOrderStep`. -/
def loadOrderFStep (state : FBoolCheckState) (name : String)
    (lits : List PBCatcher.OPBLit) : Option FBoolCheckState :=
  match findOrder name state.orders with
  | none => none
  | some O =>
    match lits.mapM PBCatcher.opbLitToPB with
    | .error _ => none
    | .ok z =>
      if loadOrderOk O z then
        some { state with coreIds := allIdsF state.db, ord := some (O, z) }
      else none

def execFStepsFuel (fuel : Nat) (state : FBoolCheckState)
    (steps : List PBCatcher.ProofStep) : Option FBoolCheckState :=
  match steps with
  | [] => some state
  | step :: rest =>
    let stepResult : Option FBoolCheckState := match step with
      | .formulaSize n =>
        if state.formulaSize != n then none else some state
      | .pol ops =>
        match execFPolRPNBool ops state.db with
        | some result =>
          let newDb := state.db.insert state.nextId
            (normalizeFConstr result)
          some { state with db := newDb, nextId := state.nextId + 1 }
        | none => none
      | .rup constr hints =>
        match PBCatcher.opbConstrToPB constr with
        | .ok pbConstr =>
          let fc := toFConstr pbConstr
          if !verifyFRupBool (rupNegateF fc) hints state.db
              state.numVars then none
          else
            let newDb := state.db.insert state.nextId
              (normalizeFConstr fc)
            some { state with db := newDb, nextId := state.nextId + 1 }
        | .error _ => none
      | .pbc constr innerSteps resultId =>
        if innerSteps.any innerStepForbidden then none
        else match fuel with
        | 0 => none
        | n + 1 =>
          match PBCatcher.opbConstrToPB constr with
          | .ok pbConstr =>
            let fc := toFConstr pbConstr
            let cs := fc.coeffSum
            if fc.degree > cs then none
            else
              let negId := state.nextId
              if innerSteps.all (frameStep negId) then
                -- on the database itself: `state` gives up its reference first, so
                -- that the insertions below work in place
                let db := state.db
                let state := { state with db := {} }
                let subState : FBoolCheckState :=
                  { state with
                    db := db.insert negId (normalizeFConstr (fc.negateWith cs))
                    nextId := negId + 1 }
                match execFStepsFuel n subState innerSteps.toList with
                | some finalSub =>
                  match finalSub.db[resultId]? with
                  | some c =>
                    if !c.isContra then none
                    else
                      let fin := finalSub.nextId
                      some { state with
                        db := (eraseIds finalSub.db negId (fin - negId)).insert fin
                          (normalizeFConstr fc)
                        nextId := fin + 1 }
                  | none => none
                | none => none
              else
              let savedDb := state.db
              let dbWithNeg := state.db.insert negId
                (normalizeFConstr (fc.negateWith cs))
              let subState : FBoolCheckState :=
                { state with db := dbWithNeg, nextId := negId + 1 }
              match execFStepsFuel n subState innerSteps.toList with
              | some finalSub =>
                match finalSub.db[resultId]? with
                | some c =>
                  if !c.isContra then none
                  else
                    let restoredDb := savedDb.insert finalSub.nextId
                      (normalizeFConstr fc)
                    some { state with
                      db := restoredDb
                      nextId := finalSub.nextId + 1 }
                | none => none
              | none => none
          | .error _ => none
      | .ia constr premise =>
        match premise with
        | none => none
        | some pid =>
          match state.db[pid]? with
          | none => none
          | some S =>
            match PBCatcher.opbConstrToPB constr with
            | .error _ => none
            | .ok T0 =>
              let T := normalizeFConstr (toFConstr T0)
              if impliesSyntacticF (normalizeFConstr S) T then
                some { state with
                  db := state.db.insert state.nextId T
                  nextId := state.nextId + 1 }
              else none
      | .red constr substPairs goals =>
        match fuel with
        | 0 => none
        | n + 1 =>
          redFStep (execFStepsFuel n) state constr substPairs (goalsToItems goals) none
      | .dom constr substPairs goals =>
        match fuel with
        | 0 => none
        | n + 1 =>
          domFStep (execFStepsFuel n) state constr substPairs (goalsToItems goals) none
      | .strengthening rule constr substPairs items qedHint =>
        match rule with
        | .dom =>
          match fuel with
          | 0 => none
          | n + 1 =>
            domFStep (execFStepsFuel n) state constr substPairs items.toList qedHint
        | .red =>
          match fuel with
          | 0 => none
          | n + 1 =>
            redFStep (execFStepsFuel n) state constr substPairs items.toList qedHint
      | .delcChecked ids substPairs sub =>
        match fuel with
        | 0 => none
        | n + 1 => delcCheckedFStep (execFStepsFuel n) state ids substPairs sub
      | .deld ids =>
        -- the `coreOnly` disjunct decides no verdict any more: `isLStep` and
        -- `innerStepForbidden` reject `deld` in every subproof before the
        -- step loop runs it; it is kept so that the definition and its
        -- proofs stay as they are
        if ids.any state.coreIds.contains ||
            (state.coreOnly && ids.any state.db.contains) then none
        else some { state with
          db := ids.foldl (fun db id => db.erase id) state.db
          coreIds := ids.foldl (fun s id => s.erase id) state.coreIds }
      | .delc ids =>
        if (state.ord.isSome || state.s2c) && !allCoreF state then none
        else some { state with
          db := ids.foldl (fun db id => db.erase id) state.db
          coreIds := ids.foldl (fun s id => s.erase id) state.coreIds
          chk := false }
      | .core ids =>
        if ids.all state.db.contains then
          some { state with coreIds := ids.foldl (fun s id => s.insert id) state.coreIds }
        else none
      | .coreRange lo hi =>
        let core' := state.db.keys.foldl
          (fun s id => if lo ≤ id ∧ id < hi then s.insert id else s) state.coreIds
        some { state with coreIds := core' }
      | .strengtheningToCore on =>
        if on then some { state with coreIds := allIdsF state.db, s2c := true }
        else some { state with s2c := false }
      | .loadOrder (some name) lits => loadOrderFStep state name lits
      | .loadOrder none _ =>
        if state.ord.isSome then some { state with ord := none } else none
      | .defOrder od =>
        match fuel with
        | 0 => none
        | n + 1 => defOrderFStep (execFStepsFuel n) state od
      | .conclusionNone => some state
      | .output => some state
      | .conclusion id =>
        match state.db[id]? with
        | some c => if c.isContra then some state else none
        | none => none
      | .sol lits value =>
        match checkSolutionValsF state.origConstrs state.objective
            state.curObj lits with
        | none => none
        | some (bo, bc) =>
          if !solValueOk state.curOffset bc value then none
          else some { state with
            best := updBest state.best ((bc : Int) + state.curOffset)
            bestWit := updBestWit state.chk state.bestWit
              ((bo : Int) + state.offset) }
      | .soli lits value =>
        match checkSolutionValsF state.origConstrs state.objective
            state.curObj lits with
        | none => none
        | some (bo, bc) =>
          if !solValueOk state.curOffset bc value then none
          else some { state with
            db := state.db.insert state.nextId
              (toFConstr (improveConstr state.curObj bc))
            nextId := state.nextId + 1
            best := updBest state.best ((bc : Int) + state.curOffset)
            bestWit := updBestWit state.chk state.bestWit
              ((bo : Int) + state.offset)
            coreIds := state.coreIds.insert state.nextId }
      | .obji v =>
        if !state.hasObj then none
        else some { state with
          db := state.db.insert state.nextId
            (toFConstr (objiConstr state.curObj state.curOffset v))
          nextId := state.nextId + 1
          best := updBest state.best v
          coreIds := state.coreIds.insert state.nextId }
      | .eobj pobj =>
        if eobjOk state.hasObj state.curObj state.curOffset pobj then some state
        else none
      | .obju kind pobj (some (items, qedHint)) =>
        match fuel with
        | 0 => none
        | n + 1 => objuFStep (execFStepsFuel n) state kind pobj items.toList qedHint
      | .obju _ _ none => none
      | .outputClaim _ _ => some state
      | .conclusionSat _ => some state
      | .conclusionBounds _ _ _ _ => some state
      | _ => none  -- statements the checker does not support yet
    match stepResult with
    | some s => execFStepsFuel fuel s rest
    | none => none
termination_by (fuel, steps.length)

/-- Mirrors `BoolCheckState.conclCtx`. -/
def FBoolCheckState.conclCtx (s : FBoolCheckState) : ConclCtx :=
  { objective := s.objective, offset := s.offset, curObj := s.curObj,
    curOffset := s.curOffset, best := s.best, bestWit := s.bestWit,
    chk := s.chk }

/-- Runtime mirror of `PBCatcher.Reflect.hasUnsatConclusion` (same footer rule
via the shared `lastFooter` and `outputClaimOk`). -/
def hasFUnsatConclusion (steps : Array PBCatcher.ProofStep)
    (state : FBoolCheckState) : Bool :=
  state.best.isNone && match lastFooter steps with
    | some (o, .conclusion id) =>
      outputClaimOk state.conclCtx o && match state.db[id]? with
        | some c => c.isContra
        | none => false
    | _ => false

/-- `hasFUnsatConclusion` with the footer `(o, concl)` (the value of
`lastFooter`) given (`StepRefine.hasFUnsatConclusion_footer`). -/
def footerUnsatF (o concl : PBCatcher.ProofStep) (state : FBoolCheckState) : Bool :=
  state.best.isNone && match concl with
    | .conclusion id =>
      outputClaimOk state.conclCtx o && match state.db[id]? with
        | some c => c.isContra
        | none => false
    | _ => false

/-! ### The fused check

`checkProofBoolFast` and `proofClaimFast?` never hold the parsed steps. They
read the certificate once with the proof driver `PBCatcher.parseProofFold`,
run each top-level step as soon as it is parsed (`fuseStep`) and keep of the
steps only the last two, for the footer (`FooterTr`). The variable count of
the checker state is the parser's bound `init.varBound`, known before the
first step, as in `checkProofBool`. A parse error is found when the fold
reaches it, after the steps before it have been checked. `StepRefine` proves
that this is the check of the collected steps (`parseProofFold_eq`,
`foldl_fuseStep`, `FooterTr.footer_foldl`). The fuel of the step loop is the
byte length of the certificate plus one, as in `checkProofBool`. -/

/-- An output or conclusion step: `lastFooter` allows these only as the last
two steps. -/
@[inline] def footerStep (st : PBCatcher.ProofStep) : Bool :=
  isConclusionStep st || isOutputStep st

/-- The footer tracker: the last two steps pushed and whether a step before
them is an output or conclusion step. -/
structure FooterTr where
  last : Option PBCatcher.ProofStep := none
  prev : Option PBCatcher.ProofStep := none
  bad : Bool := false

/-- Push the next step onto the tracker. -/
def FooterTr.push (t : FooterTr) (st : PBCatcher.ProofStep) : FooterTr :=
  { last := some st, prev := t.last,
    bad := t.bad || match t.prev with
      | some p => footerStep p
      | none => false }

/-- `lastFooter` of the steps pushed (`StepRefine.FooterTr.footer_foldl`). -/
def FooterTr.footer (t : FooterTr) : Option (PBCatcher.ProofStep × PBCatcher.ProofStep) :=
  match t.last, t.prev with
  | some c, some o =>
    if isConclusionStep c && isOutputStep o && !t.bad then some (o, c) else none
  | _, _ => none

/-- One step of the fused check: run the step on the state (after a failed
step the state stays `none`) and push it onto the footer tracker. -/
def fuseStep (fuel : Nat) (acc : Option FBoolCheckState × FooterTr)
    (st : PBCatcher.ProofStep) : Option FBoolCheckState × FooterTr :=
  match acc with
  | (some s, t) => (execFStepsFuel fuel s [st], t.push st)
  | (none, t) => (none, t.push st)

/-- Runtime implementation of `PBCatcher.Reflect.checkProofBool`, fused: no
array or list of all steps exists (see above). -/
def checkProofBoolFast (constrs : Array Constr) (numVars : Nat)
    (objective : Objective) (names : List (String × Nat))
    (proofStr : String) : Bool :=
  match PBCatcher.parseInit (PBCatcher.VarTable.ofList names numVars) proofStr with
  | .error _ => false
  | .ok init =>
    let initState := FBoolCheckState.fromConstrs constrs init.varBound objective
    -- every step run as soon as it is parsed
    match PBCatcher.parseProofFold (proofStr.utf8ByteSize + 1)
        (fuseStep (proofStr.utf8ByteSize + 1)) (some initState, {}) init with
    | .ok (some finalState, t) _ =>
      match t.footer with
      | some (o, concl) => footerUnsatF o concl finalState
      | none => false
    | _ => false

/-! ### Conclusion claims with the hash-set solution check

`conclusionClaim` checks a witness `conclusion SAT : lits` (and the
upper-bound witness of `conclusion BOUNDS … ub : lits`) with `checkSolution`,
whose valuation `solValuation` looks a variable up in the literal list: time
(formula size) × (witness length). The functions below are `satOk`,
`upperBoundOk` and `conclusionClaim` with `checkSolution` replaced by
`checkSolutionF`, the hash-set check of the `sol` steps
(`checkSolutionValsF`); `StepRefine.conclusionClaimF_eq` proves them equal. -/

/-- Mirrors `checkSolution` (`checkSolutionValsF` with an empty second
objective). -/
def checkSolutionF (F : Array Constr) (obj : Objective)
    (lits : List PBCatcher.OPBLit) : Option Nat :=
  (checkSolutionValsF F obj [] lits).map (·.1)

/-- Mirrors `satOk`. -/
def satOkF (F : Array Constr) (obj : Objective) (bestWit : Option Int)
    (lits : Option (List PBCatcher.OPBLit)) : Bool :=
  match lits with
  | none => bestWit.isSome
  | some ls => (checkSolutionF F obj ls).isSome

/-- Mirrors `upperBoundOk`. -/
def upperBoundOkF (F : Array Constr) (obj : Objective) (offset : Int)
    (bestWit : Option Int) (ub : Option Int)
    (lits : Option (List PBCatcher.OPBLit)) : Bool :=
  match ub with
  | none => true
  | some u =>
    match lits with
    | none => match bestWit with
      | none => false
      | some b => decide (b ≤ u)
    | some ls => match checkSolutionF F obj ls with
      | none => false
      | some val => decide ((val : Int) + offset ≤ u)

/-- Mirrors `conclusionClaim`. -/
def conclusionClaimF (getC : Nat → Option Constr) (F : Array Constr)
    (ctx : ConclCtx) : PBCatcher.ProofStep → Option Claim
  | .conclusion id =>
    match getC id with
    | some c =>
      if c.isContra then
        match ctx.best with
        | none => some .unsat
        | some _ => none
      else none
    | none => none
  | .conclusionSat lits =>
    if satOkF F ctx.objective ctx.bestWit lits then some .sat else none
  | .conclusionBounds lb hint ub lits =>
    if lowerBoundOk getC ctx.curObj ctx.curOffset ctx.best (boundOpt lb)
        hint &&
        upperBoundOkF F ctx.objective ctx.offset ctx.bestWit (boundOpt ub)
          lits then
      some (.bounds (boundOpt lb) (boundOpt ub))
    else none
  | _ => none

/-- Runtime implementation of `PBCatcher.Reflect.proofClaim?`: the fast step
loop, then `conclusionClaimF` (the claim check of `conclusionClaim` with the
hash-set solution check) on the final state (database entries converted back
with `fromFConstr`). Fused as `checkProofBoolFast`: no array or list of all
steps exists. -/
def proofClaimFast? (constrs : Array Constr) (numVars : Nat)
    (objective : Objective) (offset : Int) (names : List (String × Nat))
    (proofStr : String) : Option Claim :=
  match PBCatcher.parseInit (PBCatcher.VarTable.ofList names numVars) proofStr with
  | .error _ => none
  | .ok init =>
    let initState := FBoolCheckState.fromConstrs constrs init.varBound objective
      offset
    -- every step run as soon as it is parsed
    match PBCatcher.parseProofFold (proofStr.utf8ByteSize + 1)
        (fuseStep (proofStr.utf8ByteSize + 1)) (some initState, {}) init with
    | .ok (some s, t) _ =>
      match t.footer with
      | some (o, step) =>
        let ctx := s.conclCtx
        if outputClaimOk ctx o then
          conclusionClaimF (fun id => (s.db[id]?).map fromFConstr) constrs ctx
            step
        else none
      | none => none
    | _ => none

/-- Boolean entry point for native evaluation of claims: the fast checker
certifies `claim`. Fast counterpart of `PBCatcher.Reflect.checkProofClaimBool`,
proved equal to it by `StepRefine.checkProofClaimBoolFast_eq`. -/
def checkProofClaimBoolFast (constrs : Array Constr) (numVars : Nat)
    (objective : Objective) (offset : Int) (names : List (String × Nat))
    (proofStr : String) (claim : Claim) : Bool :=
  decide (proofClaimFast? constrs numVars objective offset names proofStr =
    some claim)

end PBCatcher.Reflect.Fast
