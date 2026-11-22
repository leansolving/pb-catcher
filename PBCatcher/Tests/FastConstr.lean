/-
Copyright (c) 2026 Stefan Szeider. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Szeider
-/
import PBCatcher.ReflectFast
import PBCatcher.Tests.Normalize

/-!
# Fast constraint operations: exactness test

The fast checker (`PBCatcher.Reflect.Fast`) keeps structural knowledge about
each constraint (`FConstr.split`: a normalized block, or two blocks) and
uses it to pick cheaper exact normalization paths. This test applies random
sequences of the pol operations (add, multiply, divide, saturate, weaken,
the cuts `c`/`n`/`m`, negate, normalize) to random constraints, once through the fast
`FConstr` operations and once through the verified `Constr` operations with
the verbatim reference normalizer from `Tests/Normalize.lean`, and requires
identical results (terms in order and degree) after every operation. It
also compares the verified and the fast `rup` check on random databases
(`runRup`), checks the cuts `k c`, `k n`, `k m` for soundness by brute force
(`runCuts`), and checks their results against CakePB and VeriPB on the
cases of `Tests/data/polcut/parity.tsv` (`runParity`).
-/

namespace PBCatcher.Tests.FastConstr

open Sat.PB PBCatcher.Reflect.Fast PBCatcher.Tests.Normalize

/-- Reference: the verified data-level operations, with the verbatim copy of
the verified normalizer. -/
def refNormalize (c : Constr) : Constr := normalizeConstrRef c

def refNegate (c : Constr) : Constr := c.negate

/-- A random operation applied to a pair (fast, reference); `pool` supplies
operands for `add`. Weakening (like division and saturation) normalizes
first, as in the checkers; the variable may be absent from the constraint
or have a coefficient above the degree. -/
def step (r : Rng) (pool : Array (Constr × FConstr)) (f : FConstr) (c : Constr)
    (wv : Nat := 5) (mapV : Nat → Nat := id) :
    Option (FConstr × Constr) × Rng := Id.run do
  let (op, r1) := r.below 10
  let mut r := r1
  match op with
  | 0 =>
    let (k, r2) := r.below pool.size; r := r2
    let (pc, pf) := pool[k]!
    return (some (addFConstrs f pf, PBCatcher.addConstrs c pc), r)
  | 1 =>
    let (k, r2) := r.below 4; r := r2
    return (some (mulFConstr f k, PBCatcher.mulConstr c k), r)
  | 2 =>
    let (k, r2) := r.below 3; r := r2
    let k := k + 1
    return (some (divFConstr (normalizeFConstr f) k,
      PBCatcher.divConstr (refNormalize c) k), r)
  | 3 =>
    return (some (saturateFConstr (normalizeFConstr f),
      PBCatcher.saturateConstr (refNormalize c)), r)
  | 4 =>
    let (v, r2) := r.below wv; r := r2
    let v := mapV v
    return (some (weakenFConstr (normalizeFConstr f) v,
      PBCatcher.weakenConstr (refNormalize c) v), r)
  | 5 =>
    return (some (f.negate, refNegate c), r)
  | 7 | 8 | 9 =>
    let (k, r2) := r.below 5; r := r2
    let k := k + 1
    let nf := normalizeFConstr f
    let nc := refNormalize c
    if op == 7 then return (some (cgDivFConstr nf k, Sat.PB.cgDivConstr nc k), r)
    else if op == 8 then return (some (mirFConstr nf k, Sat.PB.mirConstr nc k), r)
    else return (some (mirVarFConstr nf k, Sat.PB.mirVarConstr nc k), r)
  | _ =>
    return (some (normalizeFConstr f, refNormalize c), r)

/-- Rename the variables of a constraint by `mapV`. -/
def mapConstr (mapV : Nat → Nat) (c : Constr) : Constr :=
  ⟨c.terms.map fun (a, l) => (a, match l with | .pos v => .pos (mapV v) | .neg v => .neg (mapV v)),
    c.degree⟩

/-- Random operation sequences on constraints of up to `maxLen` terms over
`nv` variables, renamed by `mapV` (an injective map to large indices makes
the literal codes sparse, so the fast paths rename them densely). -/
def runSeq (seed : UInt64) (rounds len : Nat) (nv : Nat := 3) (maxLen : Nat := 6)
    (mapV : Nat → Nat := id) : IO Unit := do
  let mut r : Rng := ⟨seed⟩
  let mut checked := 0
  for _ in [:rounds] do
    -- a pool of random constraints, some normalized (blocks), some raw
    let mut pool : Array (Constr × FConstr) := #[]
    for k in [:4] do
      let (c, r') := randConstr r nv 4 6 maxLen
      r := r'
      let c := mapConstr mapV c
      let f := toFConstr c
      if k % 2 == 0 then pool := pool.push (c, f)
      else pool := pool.push (refNormalize c, normalizeFConstr f)
    let (c0, r0) := randConstr r nv 4 6 maxLen
    r := r0
    let c0 := mapConstr mapV c0
    let mut f := toFConstr c0
    let mut c := c0
    for _ in [:len] do
      let (res, r') := step r pool f c (if nv == 3 then 5 else nv) mapV
      r := r'
      match res with
      | none => pure ()
      | some (f', c') =>
        f := f'
        c := c'
        checked := checked + 1
        if !eqConstr (fromFConstr f) c then
          throw <| IO.userError
            s!"fast/verified mismatch (seed {seed}): fast {repr (fromFConstr f)} \
              (split {f.split}), verified {repr c}"
        -- the structural flag must be truthful
        if f.split > f.coeffs.size then
          throw <| IO.userError
            s!"split {f.split} exceeds size (seed {seed}): {repr (fromFConstr f)}"
        if f.split != 0 && f.split != f.coeffs.size then
          if !(isBlock (f.coeffs.extract 0 f.split) (f.lits.extract 0 f.split) &&
              isBlock (f.coeffs.extract f.split f.coeffs.size)
                (f.lits.extract f.split f.lits.size)) then
            throw <| IO.userError s!"two-block flag wrong (seed {seed}): {repr (fromFConstr f)}"
        else if f.split != 0 && !isBlock f.coeffs f.lits then
          throw <| IO.userError s!"block flag wrong (seed {seed}): {repr (fromFConstr f)}"
  IO.println s!"fast constraint ops: seed {seed}, {checked} operations OK"

/-- Random `rup` checks: a random database (raw constraints with repeated
literals, complementary pairs and zero coefficients), a random target and
random hints (ids, `~` at any position and possibly repeated, unknown ids,
or none). The verified `verifyRupBool` and the fast `verifyFRupBool` must
agree (`numVars`, unused by both, varies). Soundness: every accepted target
is checked by brute force (each valuation satisfying the whole database
satisfies the target). Completeness control: a target of degree `0` with
`~` among resolvable hints must be accepted (its negation conflicts when the
pass reaches it); this case must occur. The count of brute-force implied
targets is printed next to the accepted count (one pass over the given hints
accepts far fewer). -/
def runRup (seed : UInt64) (rounds : Nat) : IO Unit := do
  let mut r : Rng := ⟨seed⟩
  let mut acc := 0
  let mut implied := 0
  let mut deg0 := 0
  let nv := 5
  for _ in [:rounds] do
    let (m, r1) := r.below 6; r := r1
    let mut db : Std.HashMap Nat Constr := {}
    let mut fdb : Std.HashMap Nat FConstr := {}
    for i in [:m + 1] do
      let (c, r') := randConstr r nv 3 4 4
      r := r'
      db := db.insert (i + 1) c
      fdb := fdb.insert (i + 1) (toFConstr c)
    let (t, r2) := randConstr r nv 3 3 3; r := r2
    let (nh, r3) := r.below 6; r := r3
    let mut hints : List PBCatcher.RupHint := []
    for _ in [:nh] do
      let (k, r') := r.below (m + 3); r := r'
      hints := (if k == 0 then .negC else .id k) :: hints
    let (nvSel, r4) := r.below 3; r := r4
    let numVars := if nvSel == 0 then 2 else nv
    let ok := PBCatcher.Reflect.verifyRupBool (PBCatcher.Reflect.rupNegate t) hints db numVars
    let okF := verifyFRupBool (rupNegateF (toFConstr t)) hints fdb numVars
    if ok != okF then
      throw <| IO.userError s!"rup mismatch (seed {seed}): verified {ok}, fast {okF}, \
        target {repr t}, hints {hints.length}, db {repr db.toList}"
    let hasNeg := hints.any fun h => match h with | .negC => true | .id _ => false
    let resolvable := hints.all fun h => match h with
      | .negC => true
      | .id k => db.contains k
    if t.degree == 0 && hasNeg && resolvable then
      deg0 := deg0 + 1
      if !ok then
        throw <| IO.userError s!"incomplete rup (seed {seed}): degree-0 target \
          {repr t} with `~` rejected"
    let mut isImplied := true
    for bits in [:2 ^ nv] do
      let v : Valuation := fun i => (bits >>> i) % 2 == 1
      let sat (c : Constr) : Bool := decide (c.degree ≤ evalSum v c.terms)
      if db.toList.all (fun (_, c) => sat c) && !sat t then
        isImplied := false
    if isImplied then implied := implied + 1
    if ok then
      acc := acc + 1
      if !isImplied then
        throw <| IO.userError s!"unsound rup (seed {seed}): target {repr t}"
  if deg0 == 0 then
    throw <| IO.userError s!"rup completeness control never hit (seed {seed})"
  IO.println s!"rup propagation: seed {seed}, {rounds} checks, {acc} accepted, \
    {implied} implied (brute force), {deg0} degree-0 controls accepted, \
    verified = fast, accepted targets implied"

/-- The `pol` cuts `k c`, `k n`, `k m` through the verified executor
(`execPolRPNBool`) and the fast one (`execFPolRPNBool`) on random raw
constraints (repeated literals, complementary pairs, zero coefficients;
both executors normalize first). The two must agree, and every result must
be implied by its operand: each valuation of the variables satisfying the
operand satisfies the result (brute force). `k = 0` must be rejected by both. -/
def runCuts (seed : UInt64) (rounds : Nat) : IO Unit := do
  let mut r : Rng := ⟨seed⟩
  let nv := 5
  let mut nonTrivial := 0
  for _ in [:rounds] do
    let (c, r1) := randConstr r nv 9 20 6; r := r1
    let (k0, r2) := r.below 9; r := r2
    let (opSel, r3) := r.below 3; r := r3
    let op : PBCatcher.PolOp :=
      if opSel == 0 then .divVar else if opSel == 1 then .mir else .mirVar
    let db : Std.HashMap Nat Constr := ({} : Std.HashMap Nat Constr).insert 1 c
    let fdb : Std.HashMap Nat FConstr := ({} : Std.HashMap Nat FConstr).insert 1 (toFConstr c)
    -- k = 0 is rejected
    if (PBCatcher.Reflect.execPolRPNBool [.pushId 1, .pushNat 0, op] db).isSome ||
        (execFPolRPNBool [.pushId 1, .pushNat 0, op] fdb).isSome then
      throw <| IO.userError s!"cut with k = 0 accepted (seed {seed})"
    let ops : List PBCatcher.PolOp := [.pushId 1, .pushNat (k0 + 1), op]
    match PBCatcher.Reflect.execPolRPNBool ops db, execFPolRPNBool ops fdb with
    | some rc, some fc =>
      if !eqConstr rc (fromFConstr fc) then
        throw <| IO.userError s!"cut mismatch (seed {seed}, k {k0 + 1}, {repr op}): \
          operand {repr c}, verified {repr rc}, fast {repr (fromFConstr fc)}"
      for bits in [:2 ^ nv] do
        let v : Valuation := fun i => (bits >>> i) % 2 == 1
        if c.degree ≤ evalSum v c.terms && !(rc.degree ≤ evalSum v rc.terms) then
          throw <| IO.userError s!"unsound cut (seed {seed}, k {k0 + 1}, {repr op}): \
            operand {repr c}, result {repr rc}"
      if rc.degree > 0 then nonTrivial := nonTrivial + 1
    | _, _ => throw <| IO.userError s!"cut rejected (seed {seed}): {repr c}"
  IO.println s!"pol cuts c/n/m: seed {seed}, {rounds} cuts, verified = fast, all implied \
    (brute force), {nonTrivial} with positive degree"

/-- Parse `a1 v1 a2 v2 ...` (`v > 0`: `x_v`, `v < 0`: `~x_v`, 1-based). -/
def parseTerms (s : String) : Except String (List Term) := do
  let toks := (s.splitOn " ").filter (· != "")
  let rec go : List String → Except String (List Term)
    | [] => pure []
    | a :: v :: rest => do
      let some a := a.toNat? | throw s!"bad coefficient {a}"
      let some v := v.toInt? | throw s!"bad literal {v}"
      let lit : Literal := if v > 0 then .pos (v.toNat - 1) else .neg ((-v).toNat - 1)
      return (a, lit) :: (← go rest)
    | [x] => throw s!"dangling token {x}"
  go toks

/-- The cases of `Tests/data/polcut/parity.tsv`: random normalized constraints
and divisors whose results under `k c`, `k n`, `k m` were computed from
CakePB's definitions (`var_divide`, `mir`, `var_mir`) and validated by
VeriPB 3.0.1 and CakePB with an exact equality step (`e`); see
`testcampaign/t3b/parity.py`. The verified and the fast executor must give
exactly these terms in this order, with CakePB's integer degree truncated
at `0`. -/
def runParity (path : String) : IO Unit := do
  let txt ← IO.FS.readFile path
  let mut n := 0
  let mut clamped := 0
  for line in txt.splitOn "\n" do
    if line.isEmpty || line.startsWith "#" then continue
    let fail (msg : String) : IO Unit := throw (IO.userError s!"parity {line}: {msg}")
    match line.splitOn " ; " with
    | [opk, ts, d, ets, ed] =>
      let (op, k) ← match opk.splitOn " " with
        | [o, k] =>
          let op : Option PBCatcher.PolOp :=
            if o == "c" then some .divVar else if o == "n" then some .mir
            else if o == "m" then some .mirVar else none
          match op, k.toNat? with
          | some op, some k => pure (op, k)
          | _, _ => throw (IO.userError s!"parity: bad operator {opk}")
        | _ => throw (IO.userError s!"parity: bad operator {opk}")
      let (some d, some ed) := (d.toNat?, ed.toInt?)
        | throw (IO.userError s!"parity: bad degree in {line}")
      let (.ok ts, .ok ets) := (parseTerms ts, parseTerms ets)
        | throw (IO.userError s!"parity: bad terms in {line}")
      let c : Constr := ⟨ts, d⟩
      let expected : Constr := ⟨ets, ed.toNat⟩
      if ed < 0 then clamped := clamped + 1
      let db : Std.HashMap Nat Constr := ({} : Std.HashMap Nat Constr).insert 1 c
      let fdb : Std.HashMap Nat FConstr := ({} : Std.HashMap Nat FConstr).insert 1 (toFConstr c)
      let ops : List PBCatcher.PolOp := [.pushId 1, .pushNat k, op]
      match PBCatcher.Reflect.execPolRPNBool ops db, execFPolRPNBool ops fdb with
      | some rc, some fc =>
        if !eqConstr rc expected then fail s!"verified {repr rc}"
        if !eqConstr (fromFConstr fc) expected then fail s!"fast {repr (fromFConstr fc)}"
        if !eqConstr (PBCatcher.normalizeConstr rc) rc then fail "result not normalized"
      | _, _ => fail "rejected"
      n := n + 1
    | _ => fail "malformed line"
  if n == 0 then throw (IO.userError s!"parity: no cases in {path}")
  IO.println s!"pol cuts c/n/m: {n} reference cases equal to CakePB/VeriPB \
    ({clamped} with a negative CakePB degree, truncated to 0)"

/-- A random weakening operation over the variables `0 … nv + 1` (the last
two never occur in the operands); with probability `1/den` an invalid name,
which both machines reject. Returns the operation and its variable. -/
def randWeaken (r : Rng) (nv den : Nat) : (PBCatcher.PolOp × Option Nat) × Rng :=
  let (k, r1) := r.below den
  if k == 0 then
    let (j, r2) := r1.below 4
    let name := if j == 0 then "x0" else if j == 1 then "y1" else if j == 2 then "x" else "xa"
    ((.weaken name, none), r2)
  else
    let (v, r2) := r1.below (nv + 2)
    ((.weaken s!"x{v + 1}", some v), r2)

/-- Random `pol` programs with long runs of weakenings (`xN w`): the operand
`1` or `1 2 +`, a run, optionally `2 +` and a second run, optionally a
saturation. The verified machine (`execPolRPNBool`) normalizes before every
weakening; the fast one (`execFPolRPNBool`) executes a maximal run with
`weakenRunF` (one pass on a block). Both are compared with a reference fold
that uses the verbatim normalizer. The operands are raw (repeated literals,
complementary pairs, zero coefficients), so the runs weaken variables twice,
variables that do not occur, variables that occur with both signs, and
coefficients above the degree (the degree truncated at `0` in between).
Results must be identical (terms in order, degree), or all three reject.
Requires both paths of `weakenRunF` to be exercised: a first run on a
normalized block, and one on a normalized constraint that keeps a
complementary pair blocked by the degree guard (step by step). -/
def runWeakRuns (seed : UInt64) (rounds nv maxLen maxRun den : Nat) : IO Unit := do
  let mut r : Rng := ⟨seed⟩
  let mut blk := 0
  let mut nonBlk := 0
  let mut rejected := 0
  let mut accepted := 0
  let mut weakenings := 0
  for _ in [:rounds] do
    let (c1, r1) := randConstr r nv 6 8 maxLen; r := r1
    let (c2, r2) := randConstr r nv 6 8 maxLen; r := r2
    let f1 := toFConstr c1
    let f2 := toFConstr c2
    let db : Std.HashMap Nat Constr := (({} : Std.HashMap Nat Constr).insert 1 c1).insert 2 c2
    let fdb : Std.HashMap Nat FConstr :=
      (({} : Std.HashMap Nat FConstr).insert 1 f1).insert 2 f2
    let mut ops : Array PBCatcher.PolOp := #[.pushId 1]
    let mut ref : Constr := c1
    let mut refOk := true
    let mut top : FConstr := f1
    let (sel, r3) := r.below 2; r := r3
    if sel == 1 then
      ops := (ops.push (.pushId 2)).push .add
      ref := PBCatcher.addConstrs ref c2
      top := addFConstrs top f2
    let n0 := normalizeFConstr top
    if n0.split == n0.coeffs.size then blk := blk + 1 else nonBlk := nonBlk + 1
    for part in [:2] do
      if part == 1 then
        let (more, r4) := r.below 2; r := r4
        if more == 0 then break
        ops := (ops.push (.pushId 2)).push .add
        ref := PBCatcher.addConstrs ref c2
      let (k, r5) := r.below (maxRun + 1); r := r5
      for _ in [:k + 1] do
        let ((op, v?), r6) := randWeaken r nv den; r := r6
        ops := ops.push op
        weakenings := weakenings + 1
        match v? with
        | some v => ref := PBCatcher.weakenConstr (refNormalize ref) v
        | none => refOk := false
    let (sat, r7) := r.below 3; r := r7
    if sat == 0 then
      ops := ops.push .saturate
      ref := PBCatcher.saturateConstr (refNormalize ref)
    let rv := PBCatcher.Reflect.execPolRPNBool ops.toList db
    let rf := execFPolRPNBool ops.toList fdb
    match refOk, rv, rf with
    | true, some a, some b =>
      if !eqConstr a ref || !eqConstr (fromFConstr b) ref then
        throw <| IO.userError s!"weakening run mismatch (seed {seed}): ops {repr ops}, \
          operands {repr c1} / {repr c2}: reference {repr ref}, verified {repr a}, \
          fast {repr (fromFConstr b)}"
      accepted := accepted + 1
    | false, none, none => rejected := rejected + 1
    | _, _, _ =>
      throw <| IO.userError s!"weakening run: acceptance differs (seed {seed}): ops \
        {repr ops}, reference {refOk}, verified {rv.isSome}, fast {rf.isSome}"
  if blk == 0 || nonBlk == 0 || rejected == 0 then
    throw <| IO.userError s!"weakening runs (seed {seed}): a path is not covered: \
      {blk} block starts, {nonBlk} non-block starts, {rejected} rejected"
  IO.println s!"weakening runs: seed {seed}, {rounds} pol programs, {weakenings} weakenings, \
    verified = fast = reference ({accepted} accepted, {rejected} rejected with an invalid \
    name; first run on a block {blk}, on a non-block {nonBlk})"

/-- Weakening operations on a stack whose top is not a constraint, and
invalid names right after a run: both machines reject. -/
def runWeakEdge : IO Unit := do
  let c : Constr := ⟨[(2, .pos 0), (3, .neg 1)], 2⟩
  let db : Std.HashMap Nat Constr := ({} : Std.HashMap Nat Constr).insert 1 c
  let fdb : Std.HashMap Nat FConstr := ({} : Std.HashMap Nat FConstr).insert 1 (toFConstr c)
  let progs : List (List PBCatcher.PolOp) :=
    [[.weaken "x1"], [.pushNat 3, .weaken "x1"], [.pushId 1, .pushNat 3, .weaken "x1", .weaken "x2"],
     [.pushId 1, .weaken "x1", .weaken "x0"], [.pushId 1, .weaken "x2", .weaken "z2"],
     [.pushId 1, .weaken "x1", .weaken "x2", .add]]
  for ops in progs do
    if (PBCatcher.Reflect.execPolRPNBool ops db).isSome || (execFPolRPNBool ops fdb).isSome then
      throw <| IO.userError s!"weakening edge case accepted: {repr ops}"
  IO.println s!"weakening edge cases: {progs.length} programs rejected by both"

/-- Random goal constraint with `len` terms over `nv` variables (both
polarities, so complementary pairs and repeated literals occur unless `nv`
is large), coefficients `1..maxC` and a degree below `maxD`; with
`pairAt`, a complementary pair with coefficients at least the degree is
placed at the end. -/
def randGoal (r : Rng) (len nv maxC maxD : Nat) (pairAt : Bool) : Constr × Rng := Id.run do
  let mut r := r
  let mut ts : Array Term := Array.mkEmpty (len + 2)
  for _ in [:len] do
    let (v, r1) := r.below nv; r := r1
    let (sgn, r2) := r.below 2; r := r2
    let (a, r3) := r.below maxC; r := r3
    ts := ts.push (a + 1, if sgn == 0 then .pos v else .neg v)
  let (d, r4) := r.below maxD; r := r4
  if pairAt then
    ts := ts.push (d + 1, .pos nv) |>.push (d + 1, .neg nv)
  return (⟨ts.toList, d⟩, r)

/-- The linear goal tests of the fast path (`trivialByPairF`,
`impliesSyntacticL`) against the verified quadratic ones on long random
goals: pairs present or absent, sources and targets over few or many
variables. Prints how often each test was true. -/
def runGoalTests (seed : UInt64) (rounds : Nat) : IO Unit := do
  let mut r : Rng := ⟨seed⟩
  let mut pairs := 0
  let mut imps := 0
  for k in [:rounds] do
    let (len, r1) := r.below 400; r := r1
    let (wide, r2) := r.below 3; r := r2
    let nv := if wide == 0 then 20 else if wide == 1 then 400 else 1000000
    let (g, r3) := randGoal r (len + 1) nv 6 8 (k % 5 == 0); r := r3
    let t := PBCatcher.Reflect.trivialByPair g
    if trivialByPairF g != t then
      throw <| IO.userError s!"trivialByPairF mismatch (seed {seed}) on {repr g}"
    if t then pairs := pairs + 1
    let (sLen, r4) := r.below 300; r := r4
    let (s0, r5) := randGoal r (sLen + 1) nv 6 (4 * sLen + 4) false; r := r5
    let src := PBCatcher.normalizeConstr s0
    let tgt := PBCatcher.normalizeConstr g
    let i := PBCatcher.Reflect.impliesSyntactic src tgt
    if impliesSyntacticL src tgt != i then
      throw <| IO.userError s!"impliesSyntacticL mismatch (seed {seed}) on {repr src}, {repr tgt}"
    -- a target implied by construction: the source itself with a lower degree
    let tgt2 : Constr := ⟨src.terms, src.degree / 2⟩
    let i2 := PBCatcher.Reflect.impliesSyntactic src tgt2
    if impliesSyntacticL src tgt2 != i2 then
      throw <| IO.userError s!"impliesSyntacticL mismatch (seed {seed}) on {repr src}"
    if i then imps := imps + 1
  IO.println s!"goal tests: seed {seed}, {rounds} long random goals, trivialByPairF = \
    trivialByPair ({pairs} true), impliesSyntacticL = impliesSyntactic (random target implied in \
    {imps} rounds, the weakened source in every round)"

end PBCatcher.Tests.FastConstr

open PBCatcher.Tests.FastConstr in
#eval show IO Unit from do
  runSeq 11 800 12
  runSeq 12 800 20
  runSeq 13 500 30
  -- sparse literal codes (variables up to about 10^6): the renaming paths of
  -- `normalizeArraysCore`, `normalizeTwoBlocks` and `isBlock`
  runSeq 14 600 20 40 50 (fun v => 24593 * v + 1000)
  runSeq 15 300 30 12 30 (fun v => 99991 * v + 7)
  runRup 21 20000
  runRup 22 20000
  runCuts 31 10000
  runCuts 32 10000
  runParity "PBCatcher/Tests/data/polcut/parity.tsv"
  runWeakRuns 41 4000 6 12 40 400
  runWeakRuns 42 1000 30 60 200 2000
  runWeakEdge
  runGoalTests 51 3000
