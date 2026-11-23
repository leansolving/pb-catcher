/-
Copyright (c) 2026 Stefan Szeider. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Szeider
-/
import PBCatcher.FromVeriPB

/-!
# Differential test: byte-level OPB parser vs reference parser

`parseOPBNamed` (byte-level, one pass) against `parseOPBNamedRef` (the earlier
string-based parser): both reject, or both accept with structurally equal
results (`OPBInstance.sameAs`: variable count, name table, constraints,
objective). Run at build time on
1. every `.opb` file under `PBCatcher/Tests/data/` and `applications/`;
2. hand-written edge cases, each with its expected verdict;
3. random formulas printed in OPB syntax with random layout (whitespace,
   CRLF, comments, blank lines, labels, glued relations and semicolons, named
   and `x<N>` variables, huge and negative coefficients, an objective only as
   the first statement), whose parse must also equal the formula computed
   directly from the generated statements;
4. random mutations of such files (insertions, deletions, replacements of
   characters that matter to the lexer, including NUL, form feed, byte order
   mark and no-break space; joined and duplicated lines), where only agreement
   of the two parsers is required.
`applications/difftest_opb.lean` runs 1 on any list of files (large
formulas) and 3 and 4 at larger counts.
-/

namespace PBCatcher.Tests.OPBParse

open PBCatcher

/-- Outcome of comparing the two parsers on one input. -/
inductive Verdict where
  | sameOk | sameErr
  | mismatch (detail : String)
  deriving BEq, Repr

/-- Compare `parseOPBNamed` and `parseOPBNamedRef` on `src`. -/
def compareParsers (src : String) : Verdict :=
  match parseOPBNamed src, parseOPBNamedRef src with
  | .ok a, .ok b => if a.sameAs b then .sameOk else .mismatch "both accept, results differ"
  | .error _, .error _ => .sameErr
  | .ok _, .error e => .mismatch s!"new accepts, reference rejects: {e}"
  | .error e, .ok _ => .mismatch s!"new rejects ({e}), reference accepts"

/-! ### Random formulas -/

/-- A 64-bit linear congruential generator (Knuth's MMIX constants). -/
structure Rng where
  state : UInt64

def Rng.next (g : Rng) : Nat × Rng :=
  let s := g.state * 6364136223846793005 + 1442695040888963407
  ((s >>> 33).toNat, ⟨s⟩)

/-- A number in `[0, n)` (`0` if `n = 0`). -/
def Rng.below (g : Rng) (n : Nat) : Nat × Rng :=
  let (x, g) := g.next
  (if n == 0 then 0 else x % n, g)

/-- An element of a nonempty list. -/
def Rng.pick {α} [Inhabited α] (g : Rng) (xs : List α) : α × Rng :=
  let (i, g) := g.below xs.length
  (xs[i]!, g)

/-- Variable names: `x<N>`, and named variables (including spellings close
to `x<N>`: upper-case `X1`, `x1a`, `x-1`, `x0a`). -/
def namedPool : List String :=
  ["a1", "foo", "x1a", "x-1", "x0a", "X1", "_b", "y-1", "z^2", "w[3]", "v{4}", "bar_baz", "xx"]

/-- A generated statement: integer terms over (negated?, variable name). -/
inductive GStmt where
  | constr (label : Option String) (terms : List (Int × Bool × String)) (rel : Nat) (rhs : Int)
  | obj (isMax : Bool) (terms : List (Int × Bool × String)) (constant : Option Int)

/-- A random coefficient: small, zero, negative, or huge (above `2^64`). -/
def genCoeff (g : Rng) : Int × Rng :=
  let (k, g) := g.below 10
  let (m, g) := g.below 7
  let mag : Nat := match k with
    | 0 => 0
    | 1 => 2 ^ 70 + m
    | 2 => 10 ^ 25 + m
    | 3 => 2 ^ 64 - 1 + m
    | _ => m + 1
  let (sgn, g) := g.below 3
  (if sgn == 0 then -(mag : Int) else mag, g)

def genVar (g : Rng) (maxX : Nat) (named : Bool) : String × Rng :=
  let (k, g) := g.below 4
  if named && k == 0 then g.pick namedPool
  else
    let (i, g) := g.below maxX
    (s!"x{i + 1}", g)

def genTerms (g : Rng) (n maxX : Nat) (named : Bool) :
    List (Int × Bool × String) × Rng := Id.run do
  let mut g := g
  let mut ts := #[]
  for _ in [0:n] do
    let (c, g1) := genCoeff g
    let (neg, g2) := g1.below 3
    let (v, g3) := genVar g2 maxX named
    g := g3
    ts := ts.push (c, neg == 0, v)
  return (ts.toList, g)

/-- A random statement; an objective with probability `1/12` if `objOk`. -/
def genStmt (g : Rng) (maxX : Nat) (named : Bool) (objOk : Bool := false) : GStmt × Rng :=
  let (k, g) := g.below 12
  let (n, g) := g.below 6
  let (ts, g) := genTerms g n maxX named
  if objOk && k == 0 then
    let (isMax, g) := g.below 2
    let (hasC, g) := g.below 2
    let (c, g) := genCoeff g
    (.obj (isMax == 1) ts (if hasC == 1 then some c else none), g)
  else
    let (rel, g) := g.below 3
    let (rhs, g) := genCoeff g
    let (lab, g) := g.below 5
    let (li, g) := g.below 1000
    (.constr (if lab == 0 then some s!"@c{li}_a^[b]" else none) ts rel rhs, g)

/-- A random coefficient spelling: optional `+`, leading zeros. -/
def showInt (g : Rng) (c : Int) : String × Rng :=
  let (k, g) := g.below 4
  let digits := toString c.natAbs
  let digits := if k == 3 then "00" ++ digits else digits
  (if c < 0 then "-" ++ digits else if k == 1 then "+" ++ digits else digits, g)

/-- A separator between two tokens: spaces and tabs, possibly with CRs next
to them (a CR is dropped only at the end of a piece). -/
def genSep (g : Rng) : String × Rng :=
  g.pick [" ", " ", " ", "  ", "\t", " \t ", " \r ", "\r ", " \r\r\t"]

/-- Optional whitespace (also before `;` and after a relation). -/
def genOptSep (g : Rng) : String × Rng :=
  let (k, g) := g.below 2
  if k == 0 then ("", g) else genSep g

def printTerms (g : Rng) (ts : List (Int × Bool × String)) : String × Rng := Id.run do
  let mut g := g
  let mut out := ""
  for (c, neg, v) in ts do
    let (cs, g1) := showInt g c
    let (s1, g2) := genSep g1
    let (s2, g3) := genSep g2
    g := g3
    out := out ++ cs ++ s1 ++ (if neg then "~" else "") ++ v ++ s2
  return (out, g)

def printStmt (g : Rng) (st : GStmt) : String × Rng :=
  let (lead, g) := genOptSep g
  match st with
  | .constr label ts rel rhs =>
    let (ls, g) := match label with
      | some l => let (sp, g) := genSep g; (l ++ sp, g)
      | none => ("", g)
    let (tsS, g) := printTerms g ts
    let (rs, g) := showInt g rhs
    let (s1, g) := genOptSep g
    let (s2, g) := genOptSep g
    let (s3, g) := genOptSep g
    let relS := if rel == 0 then ">=" else if rel == 1 then "<=" else "="
    (lead ++ ls ++ tsS ++ relS ++ s1 ++ rs ++ s2 ++ ";" ++ s3, g)
  | .obj isMax ts c =>
    let (sp, g) := genSep g
    let (tsS, g) := printTerms g ts
    let (cS, g) := match c with
      | some c => let (x, g) := showInt g c; (x ++ " ", g)
      | none => ("", g)
    let (s2, g) := genOptSep g
    (lead ++ (if isMax then "max:" else "min:") ++ sp ++ tsS ++ cS ++ s2 ++ ";", g)

/-- A random OPB file and its statements. -/
def genFile (g : Rng) (size : Nat) : String × List GStmt × Rng := Id.run do
  let mut g := g
  let (named, g1) := g.below 2
  let (maxX, g2) := g1.below 30
  let (crlf, g3) := g2.below 4
  let (finalNL, g4) := g3.below 3
  g := g4
  let nl := if crlf == 0 then "\r\n" else "\n"
  let mut out := "* #variable= 0 #constraint= 0\n"
  let mut sts := #[]
  for _ in [0:size] do
    let (k, g1) := g.below 10
    g := g1
    if k == 0 then
      let (c, g1) := g.pick ["* comment ; >= 3 x1", "   ", "", "\t*", "\r", "*"]
      g := g1
      out := out ++ c ++ nl
    else
      -- an objective only as the first statement
      let (st, g1) := genStmt g (maxX + 1) (named == 0) (objOk := sts.isEmpty)
      let (line, g2) := printStmt g1 st
      g := g2
      sts := sts.push st
      out := out ++ line ++ nl
  if finalNL == 0 && out.endsWith nl then
    out := (out.dropEnd nl.length).toString
  return (out, sts.toList, g)

/-- The parse result the statements must give, computed directly: indices
(`x<N>` is `N-1`, other names above the largest `x<N>` index in order of
first appearance), `≥`/`≤` normal forms with nonnegative coefficients, `=`
as `≥` then `≤`, the objective in minimization form. -/
def expected (sts : List GStmt) : OPBInstance := Id.run do
  let litsOf : GStmt → List (Int × Bool × String)
    | .constr _ ts _ _ => ts
    | .obj _ ts _ => ts
  let allVars := sts.flatMap fun st => (litsOf st).map (·.2.2)
  let maxX := allVars.foldl (init := 0) fun m v =>
    match canonXIndex? v with
    | some i => max m (i + 1)
    | none => m
  let mut order : Array (String × Nat) := #[]
  for v in allVars do
    if (canonXIndex? v).isNone && !(order.any (·.1 == v)) then
      order := order.push (v, maxX + order.size)
  let idx (v : String) : Nat :=
    match canonXIndex? v with
    | some i => i
    | none => ((order.find? (·.1 == v)).map (·.2)).getD 0
  let lit (neg : Bool) (v : String) : Sat.PB.Literal :=
    if neg then .neg (idx v) else .pos (idx v)
  -- `Σ c·l ≥ d` with integer `c`: `c < 0` becomes `|c|·¬l` and adds `|c|` to `d`
  let norm (ts : List (Int × Bool × String)) : List Sat.PB.Term × Int :=
    ts.foldr (init := ([], 0)) fun (c, neg, v) (acc, adj) =>
      if c ≥ 0 then ((c.toNat, lit neg v) :: acc, adj)
      else (((-c).toNat, (lit neg v).negate) :: acc, adj - c)
  let neg (ts : List (Int × Bool × String)) := ts.map fun (c, n, v) => (-c, n, v)
  let mut cs : Array Sat.PB.Constr := #[]
  let mut obj : Option OPBObjective := none
  for st in sts do
    match st with
    | .constr _ ts rel rhs =>
      let (gt, gadj) := norm ts
      let (lt, ladj) := norm (neg ts)
      let ge : Sat.PB.Constr := ⟨gt, (rhs + gadj).toNat⟩
      let le : Sat.PB.Constr := ⟨lt, (-rhs + ladj).toNat⟩
      cs := if rel == 0 then cs.push ge else if rel == 1 then cs.push le
        else (cs.push ge).push le
    | .obj isMax ts c =>
      let (t, adj) := norm (if isMax then neg ts else ts)
      let c := c.getD 0
      obj := some { terms := t, offset := (if isMax then -c else c) - adj, fromMax := isMax }
  return { numVars := maxX + order.size, constrs := cs, objective := obj,
           names := order.toList }

/-- Characters that matter to the lexer, for mutations (with vertical tab, form
feed, NUL, byte order mark and no-break space, which are not blanks). -/
def mutBytes : List String :=
  [" ", "\t", "\r", "\n", ";", "*", "~", "@", ">", "<", "=", "+", "-", "0", "1",
   "x", "a", ":", "m", "\x0b", "\x0c", "\x00", "\uFEFF", "\u00A0", "é", "_", "^", "[", "%"]

/-- Apply `k` random mutations to `s`: insert, delete or replace a character
(from `mutBytes`), join a line with the next one (delete an LF), or duplicate a
line. The text stays valid UTF-8 since whole characters are inserted and
deleted. -/
def mutate (g : Rng) (s : String) (k : Nat) : String × Rng := Id.run do
  let mut g := g
  let mut cs := s.toList
  for _ in [0:k] do
    let (op, g1) := g.below 5
    let (pos, g2) := g1.below (cs.length + 1)
    let (b, g3) := g2.pick mutBytes
    g := g3
    let ins := b.toList
    if op == 0 || cs.isEmpty then
      cs := cs.take pos ++ ins ++ cs.drop pos
    else if op == 3 then
      -- join: delete the first LF at or after `pos`
      let rest := cs.drop pos
      match rest.idxOf? '\n' with
      | some i => cs := cs.take (pos + i) ++ cs.drop (pos + i + 1)
      | none => pure ()
    else if op == 4 then
      -- duplicate the line containing `pos`
      let before := cs.take pos
      let st := before.length - ((before.reverse.idxOf? '\n').getD before.length)
      let rest := cs.drop st
      let len := (rest.idxOf? '\n').map (· + 1) |>.getD rest.length
      let line := rest.take len
      let line := if line.getLast? == some '\n' then line else line ++ ['\n']
      cs := cs.take st ++ line ++ cs.drop st
    else
      let p := min pos (cs.length - 1)
      if op == 1 then cs := cs.take p ++ cs.drop (p + 1)
      else cs := cs.take p ++ ins ++ cs.drop (p + 1)
  return (String.ofList cs, g)

/-- Counts of a random campaign. -/
structure Counts where
  roundTrip : Nat := 0
  mutOk : Nat := 0
  mutErr : Nat := 0
  failures : Array String := #[]

/-- `n` random files (round trip: both parsers equal each other and the
directly computed result) and `m` mutations of each. -/
def campaign (seed n m : Nat) : Counts := Id.run do
  let mut g : Rng := ⟨seed.toUInt64⟩
  let mut c : Counts := {}
  for i in [0:n] do
    let (size, g1) := g.below 25
    let (src, sts, g2) := genFile g1 size
    g := g2
    match parseOPBNamed src, parseOPBNamedRef src with
    | .ok a, .ok b =>
      if !(a.sameAs b && a.sameAs (expected sts)) then
        c := { c with failures := c.failures.push s!"round trip {i}: results differ:\n{src}" }
      else c := { c with roundTrip := c.roundTrip + 1 }
    | .error e, _ => c := { c with failures := c.failures.push s!"round trip {i}: new rejects ({e}):\n{src}" }
    | _, .error e => c := { c with failures := c.failures.push s!"round trip {i}: reference rejects ({e}):\n{src}" }
    for _ in [0:m] do
      let (k, g1) := g.below 3
      let (src', g2) := mutate g1 src (k + 1)
      g := g2
      match compareParsers src' with
      | .sameOk => c := { c with mutOk := c.mutOk + 1 }
      | .sameErr => c := { c with mutErr := c.mutErr + 1 }
      | .mismatch d => c := { c with failures := c.failures.push s!"mutation of {i}: {d}:\n{repr src'}" }
  return c

/-- Hand-written edge cases with their expected verdict (`true`: accepted). -/
def edgeCases : List (String × Bool × String) := [
  ("empty file", true, ""),
  ("only comments and blank lines", true, "* a\n\n   \n\t* b ; >= x\n\r\n"),
  ("empty objective", true, "min: ;\n+1 x1 >= 1 ;\n"),
  ("empty objective glued", true, "min:;\n"),
  ("max objective", true, "max: +2 x1 -3 ~x2 ;\n"),
  ("objective with constant", true, "min: 1 x1 -2 x2 +7 ;\n"),
  ("objective constant only", true, "max: -5 ;\n"),
  ("objective after a comment and a blank line", true, "* c\n\nmin: 1 x1 ;\n+1 x2 >= 1 ;\n"),
  ("two objectives", false, "min: 1 x1 ;\nmax: 2 x2 3 ;\n+1 x2 >= 1 ;\n"),
  ("objective after a constraint", false, "+1 x2 >= 1 ;\nmin: 1 x1 ;\n"),
  ("second objective after constraints", false, "min: 1 x1 ;\n+1 x2 >= 1 ;\nmax: 2 x2 3 ;\n"),
  ("= and <= constraints", true, "+1 x1 +2 x2 = 2 ;\n-1 x1 +3 ~x3 <= -1 ;\n"),
  ("labels", true, "@c1 +1 x1 >= 1 ;\n@lbl_2^[x]{y} 1 x2 <= 0 ;\n"),
  ("named and x<N> variables mixed", true, "+1 foo +1 x3 >= 1 ;\n+1 x0a +1 x1a +1 X1 +1 x-1 -1 ~foo >= 0 ;\n"),
  ("x0", false, "+1 x0 >= 0 ;\n"),
  ("x01", false, "+1 x1 +1 x01 >= 1 ;\n"),
  ("~x007", false, "+1 ~x007 >= 0 ;\n"),
  ("x01 in an objective", false, "min: 1 x01 ;\n"),
  ("x01 next to x1 (a competition reader reads x1 twice)", false, "1 x1 >= 1 ;\n-1 x01 >= 0 ;\n"),
  ("named variables only", true, "+1 a1 +1 b2 >= 1 ;\n1 ~b2 1 c3 = 1 ;\n"),
  ("named variable first seen in the objective", true, "min: 1 obj_v ;\n+1 x2 >= 1 ;\n"),
  ("negated literals", true, "+1 ~x1 -1 ~x2 >= 0 ;\n"),
  ("huge coefficients", true, "+18446744073709551617 x1 -340282366920938463463374607431768211457 x2 >= -99999999999999999999999 ;\n"),
  ("negative coefficients and rhs", true, "-3 x1 -4 x2 >= -5 ;\n-1 x1 <= -2 ;\n"),
  ("zero coefficients", true, "0 x1 -0 x2 +0 ~x3 = 0 ;\n"),
  ("leading zeros", true, "007 x1 >= 0003 ;\n"),
  ("duplicate variables", true, "+1 x1 +2 x1 -1 ~x1 >= 1 ;\n"),
  ("no terms", true, ">= 0 ;\n= -3 ;\n"),
  ("glued relation and rhs", true, "+1 x1 >=1 ;\n+1 x2 <=-2;\n+1 x3 =+0 ;\n"),
  ("glued semicolon", true, "min: 1 x1;\n+1 x1 >= 1;\n"),
  ("blank lines and comments in the middle", true, "+1 x1 >= 1 ;\n\n* c\n   * c2\n+1 x2 >= 1 ;\n"),
  ("missing final newline", true, "+1 x1 >= 1 ;\n+1 x2 >= 1 ;"),
  ("CRLF line endings", true, "* c\r\nmin: 1 x2 ;\r\n+1 x1 >= 1 ;\r\n\r\n"),
  ("tabs", true, "\t+1\tx1\t>=\t1\t;\t\n"),
  ("CR at piece ends", true, "+1\r x1 \r>=\r 1 \r;\r\n"),
  ("large x index", true, "+1 x123456789012345678901234567890 >= 1 ;\n"),
  ("statement without ';'", false, "+1 x1 >= 1\n"),
  ("statement without ';' at end of file", false, "+1 x1 >= 1"),
  ("garbage token", false, "+1 x1 >= 1 ;\nfoo bar ;\n"),
  ("garbage in a term", false, "+1 x1 +1 x$ >= 1 ;\n"),
  ("CR inside a piece", false, "+1\rx1 >= 1 ;\n"),
  ("CR inside the rhs piece", false, "+1 x1 >=\r1 ;\n"),
  ("vertical tab as separator", false, "+1\x0bx1 >= 1 ;\n"),
  ("comment marker after a statement", false, "+1 x1 >= 1 ; * c\n"),
  ("comment marker inside a statement", false, "+1 x1 * >= 1 ;\n"),
  ("percent comment", false, "% c\n+1 x1 >= 1 ;\n"),
  ("two statements on a line", false, "+1 x1 >= 1 ; +1 x2 >= 1 ;\n"),
  ("double semicolon", false, "+1 x1 >= 1 ;;\n"),
  ("only a semicolon", false, ";\n"),
  ("statement over two lines", false, "+1 x1\n>= 1 ;\n"),
  ("objective over two lines", false, "min: +1 x1\n+1 x2 ;\n"),
  ("missing coefficient", false, "x1 >= 1 ;\n"),
  ("missing literal", false, "+1 >= 1 ;\n"),
  ("missing rhs", false, ">= ;\n"),
  ("relation glued to a literal", false, "+1 x1>=1 ;\n"),
  ("double relation", false, "+1 x1 >= >= 1 ;\n"),
  ("relation glued to a relation", false, "+1 x1 >=>=1 ;\n"),
  ("relation in an objective", false, "min: +1 x1 >= 1 ;\n"),
  ("constant in the middle of an objective", false, "min: 3 +1 x1 ;\n"),
  ("one-character variable", false, "+1 a >= 1 ;\n"),
  ("variable starting with a digit", false, "+1 1x >= 1 ;\n"),
  ("double negation", false, "+1 ~~x1 >= 1 ;\n"),
  ("double sign", false, "+-1 x1 >= 1 ;\n"),
  ("sign without digits", false, "+ x1 >= 1 ;\n"),
  ("digit separator", false, "1_0 x1 >= 1 ;\n"),
  ("bad label", false, "@ +1 x1 >= 1 ;\n"),
  ("label with '-'", false, "@a-b +1 x1 >= 1 ;\n"),
  ("label after the first token", false, "+1 x1 @l >= 1 ;\n"),
  ("label before an objective", false, "@l min: 1 x1 ;\n"),
  ("split objective keyword", false, "min : 1 x1 ;\n"),
  ("upper-case objective keyword", false, "MIN: 1 x1 ;\n"),
  ("objective keyword glued to a term", false, "min:1 x1 ;\n"),
  ("non-ASCII byte", false, "+1 xé >= 1 ;\n"),
  ("non-ASCII space", false, "+1 x1 >= 1 ;\n"),
  ("NUL byte", false, "+1 x1 >= 1 ;\x00\n"),
  ("form feed as separator", false, "+1\x0cx1 >= 1 ;\n"),
  ("byte order mark", false, "\uFEFF+1 x1 >= 1 ;\n"),
  ("no-break space as separator", false, "+1\u00A0x1 >= 1 ;\n"),
  ("CR as line separator", false, "+1 x1 >= 1 ;\r+1 x2 >= 1 ;\r")]

end PBCatcher.Tests.OPBParse

open PBCatcher PBCatcher.Tests.OPBParse in
#eval show IO Unit from do
  -- edge cases: the expected verdict, and agreement with the reference
  for (what, ok, src) in edgeCases do
    match compareParsers src with
    | .mismatch d => throw (IO.userError s!"OPB edge case '{what}': {d}")
    | .sameOk => unless ok do throw (IO.userError s!"OPB edge case '{what}': accepted")
    | .sameErr => if ok then throw (IO.userError s!"OPB edge case '{what}': rejected")
  -- spot checks of the values
  match parseOPBNamed "max: 3 x1 -1 bar 4 ;\n+1 foo +1 x3 >= 1 ;\n-2 ~foo +1 bar = 1 ;\n" with
  | .error e => throw (IO.userError s!"named: {e}")
  | .ok i =>
    let cs := i.constrs.map fun c => (c.terms, c.degree)
    let want : Array (List Sat.PB.Term × Nat) := #[
      ([(1, .pos 4), (1, .pos 2)], 1),
      ([(2, .pos 4), (1, .pos 3)], 3),
      ([(2, .neg 4), (1, .neg 3)], 0)]
    unless cs == want && i.numVars == 5 && i.names == [("bar", 3), ("foo", 4)] do
      throw (IO.userError s!"named: {repr cs} {i.numVars} {i.names}")
    match i.objective with
    | some o =>
      unless o.terms == [(3, .neg 0), (1, .pos 3)] && o.offset == -7 && o.fromMax do
        throw (IO.userError s!"named: objective {repr o}")
    | none => throw (IO.userError "named: objective missing")
  IO.println s!"OPB edge cases: {edgeCases.length} agree with the reference and their verdicts"

open PBCatcher PBCatcher.Tests.OPBParse in
#eval show IO Unit from do
  -- every OPB file of the test data and the applications
  let mut files : Array System.FilePath := #[]
  for dir in ["PBCatcher/Tests/data", "applications"] do
    files := files ++ (← System.FilePath.walkDir dir).filter (·.extension == some "opb")
  let mut ok := 0
  let mut err := 0
  for f in files.qsort (·.toString < ·.toString) do
    match compareParsers (← IO.FS.readFile f) with
    | .sameOk => ok := ok + 1
    | .sameErr => err := err + 1
    | .mismatch d => throw (IO.userError s!"OPB file {f}: {d}")
  unless ok ≥ 130 do throw (IO.userError s!"OPB files: only {ok} parsed")
  IO.println s!"OPB files: {ok} accepted and {err} rejected by both parsers, equal results"

open PBCatcher PBCatcher.Tests.OPBParse in
#eval show IO Unit from do
  let c := campaign 20261122 2000 10
  unless c.failures.isEmpty do
    throw (IO.userError s!"OPB random: {c.failures.size} failures, first:\n{c.failures[0]!}")
  IO.println s!"OPB random: {c.roundTrip} round trips, {c.mutOk + c.mutErr} mutations \
    ({c.mutOk} accepted, {c.mutErr} rejected by both)"
