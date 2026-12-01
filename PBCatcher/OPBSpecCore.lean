/-
Copyright (c) 2026 Stefan Szeider. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Szeider
-/

/-!
# The meaning of an OPB text (trusted specification)

The theorems that `veripb_reflect` produces are stated with the predicates of
this module: `OPBUnsat s`, `OPBSatisfiable s`, `OPBMinBounds s lb ub` and
`OPBMaxBounds s lb ub`, where `s` is the text of an OPB file as a string
literal. To know what such a theorem says, a reader reads this module and
nothing else: it has no import line, so every name below is defined here or
in Lean's core library `Init`. The rest of the OPB development is proved, not
trusted: `PBCatcher/OPBSpec.lean` (variable table and normal form),
`PBCatcher/OPBSemantics.lean` (the normal form keeps the meaning of §3),
`PBCatcher/OPBRefine.lean` (the parser computes the specification), and
`PBCatcher/ReflectText.lean` (the soundness theorems of the commands).

The definitions work on the characters of the text (`String.toList`) by
structural or length-decreasing recursion over lists.

* §1 Lexical layer: lines, blank and comment lines, tokens.
* §2 Statements: objective and constraint lines with signed integer
  coefficients and named literals; the file as an optional objective and a
  list of constraints.
* §3 Meaning: a constraint over the integers under an assignment of the
  variable names, and the four statements about a text.

## Dialect

The dialect is the linear OPB dialect read by VeriPB 3, restricted to
canonical `x`-names and a single leading objective. It differs from the
general OPB format and from the restricted format of the PB competitions
(PB24 documents "OPB general" and "OPB competition") as follows.

* One statement per line, ending with `;`; nothing but blanks may follow the
  `;` (VeriPB ignores trailing content, this dialect rejects it).
* Comments are whole lines whose first character other than a blank is `*`.
  The header line `* #variable= … #constraint= …` is a comment like any
  other: its counts are not read and not checked.
* Blanks are space, tab and CR. CRs at the ends of a piece are dropped, a CR
  inside a piece makes it invalid. Other whitespace (vertical tab, form feed,
  NUL, non-ASCII spaces such as NBSP, a byte order mark) is not blank: outside
  a comment line it makes the line invalid, so a text that starts with a byte
  order mark is rejected.
* Variable names have at least two characters,
  `[a-zA-Z_][_a-zA-Z0-9\-^\[\]{}]+` (VeriPB's names; the competition format
  allows only `x<N>`, the general format also quoted names). A name `x`
  followed only by digits must be canonical: `x<N>` with `N ≥ 1` and no
  leading zero (`isZeroXName`).
* Relations `>=`, `<=` and `=`; objectives `min:` and `max:` (the
  competition format has neither `<=` nor `max:`).
* Empty sums (`min: ;`, `>= 0 ;`) and a constant at the end of the objective
  are accepted.
* Labels `@name` before a constraint are accepted and have no meaning here.
* At most one objective, and only as the first statement.
* Linear constraints only: no products, no soft constraints.

A theorem stated with these predicates is about the text, a `String`, not
about a file on disk: the command reads the file (as UTF-8; invalid UTF-8 is
an error) and puts its content into the statement.
-/

namespace PBCatcher.OPBSpec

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
  deriving DecidableEq

/-- A token of a statement line. -/
inductive Token where
  /-- `;` -/
  | semi
  /-- `>=`, `<=` or `=` -/
  | rel (r : Rel)
  /-- any other piece -/
  | word (w : List Char)
  deriving DecidableEq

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
  match _h : l.dropWhile isBlank with
  | [] => []
  | c :: r =>
    if c == ';' then .semi :: tokens r
    else classify (dropEndCR (c :: r.takeWhile (!isSep ·))) ++ tokens (r.dropWhile (!isSep ·))
termination_by l.length
decreasing_by
  all_goals
    have h1 := congrArg List.length _h
    have h2 := (List.dropWhile_suffix (p := isBlank) (l := l)).length_le
    have h3 := (List.dropWhile_suffix (p := (!isSep ·)) (l := r)).length_le
    simp only [List.length_cons] at h1
    omega

/-! ## §2 Statements -/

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

/-- `x` followed by decimal digits with a leading `0`: `x0`, `x01`, `x007`.
No variable has such a name. The competition format reads the digits after
`x` as a number, so a competition reader takes `x01` for the variable `x1`,
while VeriPB takes it for a variable of its own. With only the canonical
spelling `x<N>` (`N ≥ 1`, no leading zero) the two readings agree on every
accepted text. -/
def isZeroXName : List Char → Bool
  | 'x' :: '0' :: ds => ds.all Char.isDigit
  | _ => false

/-- `VAR ::= [a-zA-Z_][_a-zA-Z0-9\-^\[\]{}]+` (at least two characters),
except the names of `isZeroXName`. -/
def isVar : List Char → Bool
  | c :: d :: ds => isVarStart c && (d :: ds).all isVarChar && !isZeroXName (c :: d :: ds)
  | _ => false

/-- `LIT ::= "~"? VAR`: whether the literal is negated, and the variable name. -/
def litOf? : List Char → Option (Bool × String)
  | '~' :: v => if isVar v then some (true, String.ofList v) else none
  | v => if isVar v then some (false, String.ofList v) else none

/-- `LABEL ::= "@"[a-zA-Z0-9_^\[\]{}]+` (a label has no meaning for the
statements of §3). -/
def isLabel : List Char → Bool
  | '@' :: c :: cs => (c :: cs).all fun c => isVarChar c && c != '-'
  | _ => false

/-- A term `coeff · lit` as written: a signed coefficient and a named literal,
negated (`~name`) iff `neg`. -/
structure RawTerm where
  coeff : Int
  neg : Bool
  name : String

/-- An objective as written: `min:` (`isMax = false`) or `max:`
(`isMax = true`), followed by `Σ terms + const`. -/
structure Objective where
  isMax : Bool
  terms : List RawTerm
  const : Int

/-- A constraint as written: `Σ terms rel rhs`. -/
structure Constraint where
  terms : List RawTerm
  rel : Rel
  rhs : Int

/-- A statement line. -/
inductive Stmt where
  | objective (o : Objective)
  | constraint (c : Constraint)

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
    if w = ['m', 'i', 'n', ':'] then (objBody ts).map fun (t, k) => .objective ⟨false, t, k⟩
    else if w = ['m', 'a', 'x', ':'] then (objBody ts).map fun (t, k) => .objective ⟨true, t, k⟩
    else if w.head? = some '@' then
      if isLabel w then (constrBody ts).map fun (t, r, d) => .constraint ⟨t, r, d⟩ else none
    else (constrBody (.word w :: ts)).map fun (t, r, d) => .constraint ⟨t, r, d⟩
  | ts => (constrBody ts).map fun (t, r, d) => .constraint ⟨t, r, d⟩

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

/-- An OPB file: its objective, if it has one, and its constraints in order. -/
structure File where
  objective : Option Objective
  constraints : List Constraint

/-- The constraints of a list of statements; `none` if it contains an objective. -/
def constraintsOf : List Stmt → Option (List Constraint)
  | [] => some []
  | .constraint c :: sts => (constraintsOf sts).map (c :: ·)
  | .objective _ :: _ => none

/-- The file of a list of statements: an objective may only be the first
statement. -/
def fileOf : List Stmt → Option File
  | .objective o :: sts => (constraintsOf sts).map fun cs => ⟨some o, cs⟩
  | sts => (constraintsOf sts).map fun cs => ⟨none, cs⟩

/-- The file of an OPB text; `none` if the text is not in the dialect. -/
def readFile (s : String) : Option File :=
  (readLines (splitLines s.toList)).bind fileOf

/-! ## §3 Meaning -/

/-- The value (`0`/`1`) of the literal of a term under an assignment `ρ` of
the variable names. -/
def RawTerm.litVal (ρ : String → Bool) (t : RawTerm) : Int :=
  if ρ t.name != t.neg then 1 else 0

/-- `Σ coeff · [lit]` over the integers. -/
def rawSum (ρ : String → Bool) : List RawTerm → Int
  | [] => 0
  | t :: ts => t.coeff * t.litVal ρ + rawSum ρ ts

/-- `ρ` satisfies a constraint: `Σ coeff · [lit] rel rhs` over the integers. -/
def Constraint.holds (ρ : String → Bool) (c : Constraint) : Prop :=
  match c.rel with
  | .ge => rawSum ρ c.terms ≥ c.rhs
  | .le => rawSum ρ c.terms ≤ c.rhs
  | .eq => rawSum ρ c.terms = c.rhs

/-- `ρ` is a solution of the file: it satisfies every constraint. -/
def File.Solution (F : File) (ρ : String → Bool) : Prop :=
  ∀ c ∈ F.constraints, c.holds ρ

/-- The value `Σ coeff · [lit] + const` of an objective under `ρ`. -/
def Objective.value (o : Objective) (ρ : String → Bool) : Int :=
  rawSum ρ o.terms + o.const

/-- The OPB text `s` is in the dialect and its constraints have no solution. -/
def OPBUnsat (s : String) : Prop :=
  ∃ F, readFile s = some F ∧ ∀ ρ, ¬ F.Solution ρ

/-- The OPB text `s` is in the dialect and its constraints have a solution. -/
def OPBSatisfiable (s : String) : Prop :=
  ∃ F, readFile s = some F ∧ ∃ ρ, F.Solution ρ

/-- Bounds on the minimum: the OPB text `s` is in the dialect, its objective
is `min: f`, every solution has `f ≥ lb` (`lb = none`: there is no solution),
and some solution has `f ≤ ub` (`ub = none`: no claim). -/
def OPBMinBounds (s : String) (lb ub : Option Int) : Prop :=
  ∃ F f, readFile s = some F ∧ F.objective = some f ∧ f.isMax = false ∧
    (match lb with
     | none => ∀ ρ, ¬ F.Solution ρ
     | some lb => ∀ ρ, F.Solution ρ → lb ≤ f.value ρ) ∧
    (match ub with
     | none => True
     | some ub => ∃ ρ, F.Solution ρ ∧ f.value ρ ≤ ub)

/-- Bounds on the maximum: the OPB text `s` is in the dialect, its objective
is `max: f`, every solution has `f ≤ ub` (`ub = none`: there is no solution),
and some solution has `f ≥ lb` (`lb = none`: no claim). -/
def OPBMaxBounds (s : String) (lb ub : Option Int) : Prop :=
  ∃ F f, readFile s = some F ∧ F.objective = some f ∧ f.isMax = true ∧
    (match ub with
     | none => ∀ ρ, ¬ F.Solution ρ
     | some ub => ∀ ρ, F.Solution ρ → f.value ρ ≤ ub) ∧
    (match lb with
     | none => True
     | some lb => ∃ ρ, F.Solution ρ ∧ lb ≤ f.value ρ)

end PBCatcher.OPBSpec
