/-
Copyright (c) 2026 Stefan Szeider. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Szeider
-/
import PBCatcher.OPBSpec
import PBCatcher.OPBSemantics

/-!
# The byte-level OPB parser refines the specification

`parseOPBNamed_toOption`: for every text `s`,
`(parseOPBNamed s).toOption = OPBSpec.opbSpec s`, that is, `parseOPBNamed s`
succeeds iff the specification reader does, and then with the same instance.
Hence `parseOPBNamed_denotes`: `parseOPBNamed s = .ok I → OPBDenotes s I`, and
the corollaries `parseOPBNamed_unsat`, `parseOPBNamed_sat`,
`parseOPBNamed_minBounds`, `parseOPBNamed_maxBounds`, which turn a checker
statement about the parse into a statement of `PBCatcher/OPBSpecCore.lean`
about the text.

Proof outline:
* §A bytes: `byteAt s i` is the `i`-th byte of `bytes s.toList`
  (`String.utf8EncodeChar` of every character); a character below 128 is one
  byte, every byte of a larger one is at least 128.
* §B scanning: the parser's scanning loops are `takeWhile`/`all` on the byte
  list; for byte predicates that are constant on bytes `≥ 128` they are the
  corresponding character-level operations of the specification.
* §C tokens: `Reads s i ts p`: reading tokens from byte position `i` gives the
  specification tokens `ts` and the end of the line at `p`.
* §D statements: the parser's statement functions against `objBody`,
  `constrBody`, `readStmt`, with the parser state described by the list of
  names seen so far.
* §E lines and the file: the parser's objective check (an objective only in
  the initial state, `stmtStepChk`) is `fileOf` (`foldlM_chk_init`).
-/

namespace PBCatcher.OPBRefine

open PBCatcher.OPBSpec

/-! ## §A Bytes -/

/-- The UTF-8 bytes of a list of characters. -/
def bytes (l : List Char) : List UInt8 := l.flatMap String.utf8EncodeChar

/-- The number of UTF-8 bytes of a list of characters. -/
def bl (l : List Char) : Nat := (bytes l).length

@[simp] theorem bytes_nil : bytes [] = [] := rfl
@[simp] theorem bytes_cons (c : Char) (l : List Char) :
    bytes (c :: l) = String.utf8EncodeChar c ++ bytes l := by simp [bytes]
@[simp] theorem bytes_append (l l' : List Char) : bytes (l ++ l') = bytes l ++ bytes l' := by
  simp [bytes]
@[simp] theorem length_bytes (l : List Char) : (bytes l).length = bl l := rfl
@[simp] theorem bl_nil : bl [] = 0 := rfl
@[simp] theorem bl_cons (c : Char) (l : List Char) : bl (c :: l) = c.utf8Size + bl l := by
  simp [bl, bytes]
@[simp] theorem bl_append (l l' : List Char) : bl (l ++ l') = bl l + bl l' := by
  simp [bl, bytes]
theorem enc_length (c : Char) : (String.utf8EncodeChar c).length = c.utf8Size := by simp

theorem toByteArray_eq (s : String) : s.toByteArray = (bytes s.toList).toByteArray := by
  rw [← String.utf8Encode_toList]; rfl

theorem utf8ByteSize_eq (s : String) : s.utf8ByteSize = (bytes s.toList).length := by
  simp [String.utf8ByteSize, toByteArray_eq]

theorem byteAt_eq (s : String) (i : Nat) : byteAt s i = (bytes s.toList).getD i 0 := by
  unfold byteAt
  split
  · rename_i h
    have h' : i < (bytes s.toList).length := by rwa [← utf8ByteSize_eq]
    simp only [String.getUTF8Byte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h',
      Option.getD_some]
    have := toByteArray_eq s
    simp only [this, List.getElem_toByteArray]
  · rename_i h
    have h' : ¬ i < (bytes s.toList).length := by rwa [← utf8ByteSize_eq]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h')]

theorem val_le_iff (c : Char) (k : Nat) (hk : k < 2 ^ 32) :
    c.val ≤ UInt32.ofNatLT k hk ↔ c.toNat ≤ k := by
  rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNatLT]; rfl

theorem utf8Size_eq (c : Char) : c.utf8Size =
    if c.toNat ≤ 127 then 1 else if c.toNat ≤ 2047 then 2 else if c.toNat ≤ 65535 then 3 else 4 := by
  unfold Char.utf8Size
  simp only [val_le_iff]

theorem utf8Size_one {c : Char} (h : c.toNat < 128) : c.utf8Size = 1 := by
  rw [utf8Size_eq]; simp [show c.toNat ≤ 127 by omega]

/-- A character below 128 is the single byte of its code. -/
theorem enc_ascii {c : Char} (h : c.toNat < 128) :
    String.utf8EncodeChar c = [c.toNat.toUInt8] := by
  rw [String.utf8EncodeChar_eq_singleton (utf8Size_one h)]
  rfl

theorem enc_ne_nil (c : Char) : String.utf8EncodeChar c ≠ [] := String.utf8EncodeChar_ne_nil

theorem high_or (x : UInt8) (k : UInt8) (hk : 128 ≤ k.toNat) : 128 ≤ (x ||| k).toNat := by
  rw [UInt8.toNat_or]
  exact Nat.le_trans hk (Nat.right_le_or)

/-- Every byte of a character from 128 on is at least 128. -/
theorem enc_high {c : Char} (h : 128 ≤ c.toNat) :
    ∀ b ∈ String.utf8EncodeChar c, 128 ≤ b.toNat := by
  have hs : c.utf8Size ≠ 1 := by
    rw [utf8Size_eq]
    simp only [show ¬ c.toNat ≤ 127 by omega, ite_false]
    split
    · omega
    · split <;> omega
  have := Char.utf8Size_pos c
  have := Char.utf8Size_le_four c
  rcases (by omega : c.utf8Size = 2 ∨ c.utf8Size = 3 ∨ c.utf8Size = 4) with h2 | h3 | h4
  · rw [String.utf8EncodeChar_eq_cons_cons h2]
    intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> exact high_or _ _ (by decide)
  · rw [String.utf8EncodeChar_eq_cons_cons_cons h3]
    intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> exact high_or _ _ (by decide)
  · rw [String.utf8EncodeChar_eq_cons_cons_cons_cons h4]
    intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> exact high_or _ _ (by decide)

/-- A byte predicate `P` and a character predicate `Q` are compatible if every
byte of every character has the `P`-value of the `Q`-value of the character. -/
def Compat (P : UInt8 → Bool) (Q : Char → Bool) : Prop :=
  ∀ c : Char, ∀ b ∈ String.utf8EncodeChar c, P b = Q c

/-- Compatibility from the 128 ASCII cases and the value on high bytes. -/
theorem compat_of (P : UInt8 → Bool) (Q : Char → Bool) (q : Bool)
    (hlo : ∀ n, n < 128 → P n.toUInt8 = Q (Char.ofNat n))
    (hhi : ∀ b : UInt8, 128 ≤ b.toNat → P b = q)
    (hq : ∀ c : Char, 128 ≤ c.toNat → Q c = q) : Compat P Q := by
  intro c b hb
  by_cases h : c.toNat < 128
  · rw [enc_ascii h] at hb
    simp only [List.mem_singleton] at hb
    subst hb
    have := hlo c.toNat h
    rwa [Char.ofNat_toNat] at this
  · rw [hhi b (enc_high (by omega) b hb), hq c (by omega)]

theorem takeWhile_bytes {P : UInt8 → Bool} {Q : Char → Bool} (hc : Compat P Q) :
    ∀ r : List Char, (bytes r).takeWhile P = bytes (r.takeWhile Q)
  | [] => rfl
  | c :: r => by
    simp only [bytes_cons, List.takeWhile_cons]
    cases hq : Q c
    · obtain ⟨b, bs, he⟩ := List.exists_cons_of_ne_nil (enc_ne_nil c)
      rw [he, List.cons_append, List.takeWhile_cons]
      have := hc c b (by rw [he]; exact List.mem_cons_self)
      simp [this, hq]
    · simp only [ite_true, bytes_cons]
      rw [List.takeWhile_append_of_pos (fun b hb => by rw [hc c b hb, hq])]
      rw [takeWhile_bytes hc r]

theorem dropWhile_bytes {P : UInt8 → Bool} {Q : Char → Bool} (hc : Compat P Q) :
    ∀ r : List Char, (bytes r).dropWhile P = bytes (r.dropWhile Q)
  | [] => rfl
  | c :: r => by
    simp only [bytes_cons, List.dropWhile_cons]
    cases hq : Q c
    · obtain ⟨b, bs, he⟩ := List.exists_cons_of_ne_nil (enc_ne_nil c)
      rw [he, List.cons_append, List.dropWhile_cons]
      have := hc c b (by rw [he]; exact List.mem_cons_self)
      simp [this, hq, bytes_cons, he]
    · simp only [ite_true]
      rw [List.dropWhile_append_of_pos (fun b hb => by rw [hc c b hb, hq])]
      rw [dropWhile_bytes hc r]

theorem all_bytes {P : UInt8 → Bool} {Q : Char → Bool} (hc : Compat P Q) :
    ∀ r : List Char, (bytes r).all P = r.all Q
  | [] => rfl
  | c :: r => by
    simp only [bytes_cons, List.all_append, List.all_cons, all_bytes hc r]
    congr 1
    obtain ⟨b, bs, he⟩ := List.exists_cons_of_ne_nil (enc_ne_nil c)
    have hall : (String.utf8EncodeChar c).all P = Q c := by
      cases hq : Q c
      · rw [he]; simp [hc c b (by rw [he]; exact List.mem_cons_self), hq]
      · exact List.all_eq_true.mpr fun b hb => by rw [hc c b hb, hq]
    exact hall

theorem takeWhile_append_stop {α} {Q : α → Bool} {rest : List α}
    (hr : ∀ x, rest.head? = some x → Q x = false) :
    ∀ l : List α, (l ++ rest).takeWhile Q = l.takeWhile Q
  | [] => by
    cases rest with
    | nil => rfl
    | cons x _ => simp [hr x rfl]
  | c :: l => by
    simp only [List.cons_append, List.takeWhile_cons]
    split <;> simp [takeWhile_append_stop hr l]

theorem dropWhile_append_stop {α} {Q : α → Bool} {rest : List α}
    (hr : ∀ x, rest.head? = some x → Q x = false) :
    ∀ l : List α, (l ++ rest).dropWhile Q = l.dropWhile Q ++ rest
  | [] => by
    cases rest with
    | nil => rfl
    | cons x _ => simp [hr x rfl]
  | c :: l => by
    simp only [List.cons_append, List.dropWhile_cons]
    split
    · exact dropWhile_append_stop hr l
    · simp

/-! ## §B Scanning -/


/-- A scanning loop that stops at the first byte with `S`. -/
theorem scan_eq (s : String) (S : UInt8 → Bool) (f : Nat → Nat)
    (hf : ∀ i, f i = if i < s.utf8ByteSize then (if S (byteAt s i) then i else f (i + 1)) else i)
    (i : Nat) : f i = i + (((bytes s.toList).drop i).takeWhile (fun b => !S b)).length := by
  rw [hf i]
  by_cases hi : i < (bytes s.toList).length
  · rw [ite_eq_left (by rwa [utf8ByteSize_eq])]
    rw [List.drop_eq_getElem_cons hi, byteAt_eq, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi, Option.getD_some, List.takeWhile_cons]
    cases hS : S (bytes s.toList)[i]
    · simp only [Bool.not_false, ite_true, List.length_cons, Bool.false_eq_true, ite_false]
      rw [scan_eq s S f hf (i + 1)]; omega
    · simp
  · rw [ite_eq_right (by rwa [utf8ByteSize_eq])]
    simp [List.drop_eq_nil_of_le (Nat.le_of_not_lt hi)]
termination_by (bytes s.toList).length - i
decreasing_by all_goals (have e : (bytes s.toList).length = bl s.toList := rfl; simp_wf; omega)

/-- A range check `g i = P (byteAt s i) && g (i+1)` up to `e ≤ n`. -/
theorem rangeAll_eq (s : String) (P : UInt8 → Bool) (e : Nat) (he : e ≤ (bytes s.toList).length)
    (g : Nat → Bool) (hg : ∀ i, g i = if i < e then P (byteAt s i) && g (i + 1) else true)
    (i : Nat) : g i = (((bytes s.toList).drop i).take (e - i)).all P := by
  rw [hg i]
  by_cases hi : i < e
  · rw [ite_eq_left hi, List.drop_eq_getElem_cons (by omega), byteAt_eq, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), Option.getD_some,
      show e - i = (e - (i + 1)) + 1 by omega, List.take_succ_cons, List.all_cons,
      rangeAll_eq s P e he g hg (i + 1)]
  · rw [ite_eq_right hi, show e - i = 0 by omega]
    simp
termination_by e - i

/-- Space, tab, CR (`skipWs`). -/
def wsB (b : UInt8) : Bool := b == 32 || b == 9 || b == 13
/-- Space, tab, `;`, LF (`pieceEnd`). -/
def sepB (b : UInt8) : Bool := b == 32 || b == 9 || b == 59 || b == 10
/-- LF (`lineEnd`). -/
def lfB (b : UInt8) : Bool := b == 10
/-- A decimal digit (`allDigits`). -/
def digitB (b : UInt8) : Bool := b ≥ 48 && b ≤ 57
/-- A byte of a label after `@` (`allLabelBytes`). -/
def labelB (b : UInt8) : Bool := opbVarByte b && b != 45

theorem skipWs_eq (s : String) (i : Nat) :
    OPB.skipWs s i = i + (((bytes s.toList).drop i).takeWhile wsB).length := by
  have := scan_eq s (fun b => !wsB b) (OPB.skipWs s) (fun i => by
    rw [OPB.skipWs]
    by_cases h : i < s.utf8ByteSize
    · simp only [h, dite_true, ite_true]
      show (if wsB (byteAt s i) then _ else _) = _
      by_cases hw : wsB (byteAt s i) = true <;> simp [hw]
    · simp [h]) i
  simpa using this

theorem pieceEnd_eq (s : String) (i : Nat) :
    OPB.pieceEnd s i = i + (((bytes s.toList).drop i).takeWhile (fun b => !sepB b)).length := by
  refine scan_eq s sepB (OPB.pieceEnd s) (fun i => ?_) i
  rw [OPB.pieceEnd]
  by_cases h : i < s.utf8ByteSize
  · simp only [h, dite_true, ite_true]; rfl
  · simp [h]

theorem lineEnd_eq (s : String) (i : Nat) :
    OPB.lineEnd s i = i + (((bytes s.toList).drop i).takeWhile (fun b => !lfB b)).length := by
  refine scan_eq s lfB (OPB.lineEnd s) (fun i => ?_) i
  rw [OPB.lineEnd]
  by_cases h : i < s.utf8ByteSize
  · simp only [h, dite_true, ite_true]; rfl
  · simp [h]

theorem allDigits_eq (s : String) (i e : Nat) (he : e ≤ (bytes s.toList).length) :
    OPB.allDigits s i e = (((bytes s.toList).drop i).take (e - i)).all digitB := by
  refine rangeAll_eq s digitB e he (fun i => OPB.allDigits s i e) (fun i => ?_) i
  show OPB.allDigits s i e = _
  rw [OPB.allDigits]
  by_cases h : i < e
  · simp only [h, dite_true, ite_true]; rfl
  · simp [h]

theorem allVarBytes_eq (s : String) (i e : Nat) (he : e ≤ (bytes s.toList).length) :
    OPB.allVarBytes s i e = (((bytes s.toList).drop i).take (e - i)).all opbVarByte := by
  refine rangeAll_eq s opbVarByte e he (fun i => OPB.allVarBytes s i e) (fun i => ?_) i
  show OPB.allVarBytes s i e = _
  rw [OPB.allVarBytes]
  by_cases h : i < e
  · simp only [h, dite_true, ite_true]
  · simp [h]

theorem allLabelBytes_eq (s : String) (i e : Nat) (he : e ≤ (bytes s.toList).length) :
    OPB.allLabelBytes s i e = (((bytes s.toList).drop i).take (e - i)).all labelB := by
  refine rangeAll_eq s labelB e he (fun i => OPB.allLabelBytes s i e) (fun i => ?_) i
  show OPB.allLabelBytes s i e = _
  rw [OPB.allLabelBytes]
  by_cases h : i < e
  · simp only [h, dite_true, ite_true, labelB, Bool.and_assoc]
  · simp [h]

theorem digitsVal_eq (s : String) (e : Nat) (he : e ≤ (bytes s.toList).length) (i acc : Nat) :
    OPB.digitsVal s i e acc =
      (((bytes s.toList).drop i).take (e - i)).foldl (fun a b => a * 10 + (b - 48).toNat) acc := by
  rw [OPB.digitsVal]
  by_cases hi : i < e
  · have hi' : i < (bytes s.toList).length := by omega
    rw [dite_eq_left hi, List.drop_eq_getElem_cons hi', byteAt_eq,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some,
      show e - i = (e - (i + 1)) + 1 by omega, List.take_succ_cons, List.foldl_cons,
      digitsVal_eq s e he (i + 1)]
  · rw [dite_eq_right hi, show e - i = 0 by omega]
    simp
termination_by e - i

/-! ### Character predicates against byte predicates -/

theorem high_of (P : UInt8 → Bool) (q : Bool) (h : ∀ n, n < 256 → 128 ≤ n → P n.toUInt8 = q) :
    ∀ b : UInt8, 128 ≤ b.toNat → P b = q := fun b hb => by
  have := h b.toNat b.toNat_lt hb
  rwa [show b.toNat.toUInt8 = b from UInt8.ofNat_toNat] at this

theorem char_beq_high {c : Char} (hc : 128 ≤ c.toNat) {d : Char} (hd : d.toNat < 128) :
    (c == d) = false := by
  apply beq_eq_false_iff_ne.mpr
  intro h; subst h; omega

theorem char_le_high {c : Char} (hc : 128 ≤ c.toNat) {d : Char} (hd : d.toNat < 128) :
    decide (c ≤ d) = false := by
  apply decide_eq_false
  show ¬ c.val ≤ d.val
  rw [UInt32.le_iff_toNat_le]
  show ¬ c.toNat ≤ d.toNat
  omega

theorem char_ge_high {c : Char} (hc : 128 ≤ c.toNat) {d : Char} (hd : d.toNat < 128) :
    decide (d ≤ c) = true := by
  apply decide_eq_true
  show d.val ≤ c.val
  rw [UInt32.le_iff_toNat_le]
  show d.toNat ≤ c.toNat
  omega

theorem isDigit_high {c : Char} (hc : 128 ≤ c.toNat) : c.isDigit = false := by
  simp only [Char.isDigit, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  right
  rw [UInt32.le_iff_toNat_le]
  show ¬ c.toNat ≤ _
  simp; omega

theorem isVarStart_high {c : Char} (hc : 128 ≤ c.toNat) : isVarStart c = false := by
  simp (disch := decide) only [isVarStart, char_le_high hc, char_beq_high hc, Bool.and_false,
    Bool.or_false]

theorem isVarChar_high {c : Char} (hc : 128 ≤ c.toNat) : isVarChar c = false := by
  simp (disch := decide) only [isVarChar, isVarStart_high hc, isDigit_high hc,
    char_beq_high hc, Bool.or_false]

theorem compat_ws : Compat wsB isBlank :=
  compat_of _ _ false (by decide +kernel) (high_of _ _ (by decide +kernel)) fun c hc => by
    simp (disch := decide) only [isBlank, char_beq_high hc, Bool.or_false]

theorem compat_sep : Compat (fun b => !sepB b) (fun c => !isSep c) :=
  compat_of _ _ true (by decide +kernel) (high_of _ _ (by decide +kernel)) fun c hc => by
    simp (disch := decide) only [isSep, char_beq_high hc, Bool.or_false, Bool.not_false]

theorem compat_lf : Compat (fun b => !lfB b) (fun c => c != '\n') :=
  compat_of _ _ true (by decide +kernel) (high_of _ _ (by decide +kernel)) fun c hc => by
    simp (disch := decide) only [bne, char_beq_high hc, Bool.not_false]

theorem compat_digit : Compat digitB Char.isDigit :=
  compat_of _ _ false (by decide +kernel) (high_of _ _ (by decide +kernel)) fun c hc => isDigit_high hc

theorem compat_var : Compat opbVarByte isVarChar :=
  compat_of _ _ false (by decide +kernel) (high_of _ _ (by decide +kernel)) fun c hc => isVarChar_high hc

theorem compat_label : Compat labelB (fun c => isVarChar c && c != '-') :=
  compat_of _ _ false (by decide +kernel) (high_of _ _ (by decide +kernel)) fun c hc => by
    simp [isVarChar_high hc]

/-- First byte of a variable (`isVar`). -/
def startB (b : UInt8) : Bool := (b ≥ 97 && b ≤ 122) || (b ≥ 65 && b ≤ 90) || b == 95

theorem compat_start : Compat startB isVarStart :=
  compat_of _ _ false (by decide +kernel) (high_of _ _ (by decide +kernel)) fun c hc =>
    isVarStart_high hc

/-! ### Positions -/

/-- Byte position `i` of `s` is the start of the character suffix `r`. -/
def Pos (s : String) (i : Nat) (r : List Char) : Prop :=
  ∃ pre, s.toList = pre ++ r ∧ bl pre = i

theorem Pos.start (s : String) : Pos s 0 s.toList := ⟨[], by simp, rfl⟩

theorem Pos.drop {s : String} {i : Nat} {r : List Char} (h : Pos s i r) :
    (bytes s.toList).drop i = bytes r := by
  obtain ⟨pre, h1, h2⟩ := h
  rw [h1, bytes_append, ← h2, show bl pre = (bytes pre).length from rfl, List.drop_left]

theorem Pos.len {s : String} {i : Nat} {r : List Char} (h : Pos s i r) :
    i + bl r = (bytes s.toList).length := by
  obtain ⟨pre, h1, h2⟩ := h
  rw [h1, bytes_append, List.length_append, ← h2]; rfl

theorem Pos.size {s : String} {i : Nat} {r : List Char} (h : Pos s i r) :
    s.utf8ByteSize = i + bl r := by
  rw [utf8ByteSize_eq, h.len]

theorem Pos.append {s : String} {i : Nat} {l r : List Char} (h : Pos s i (l ++ r)) :
    Pos s (i + bl l) r := by
  obtain ⟨pre, h1, h2⟩ := h
  exact ⟨pre ++ l, by rw [h1, List.append_assoc], by simp [h2]⟩

theorem bl_ascii {c : Char} (h : c.toNat < 128) : bl [c] = 1 := by simp [utf8Size_one h]

theorem bl_pos {c : Char} {l : List Char} : 0 < bl (c :: l) := by
  rw [bl_cons]
  have := Char.utf8Size_pos c
  omega

theorem bl_eq_zero {l : List Char} : bl l = 0 ↔ l = [] := by
  cases l with
  | nil => simp
  | cons c l => simp only [reduceCtorEq, iff_false]; have := @bl_pos c l; omega

theorem Pos.cons {s : String} {i : Nat} {c : Char} {r : List Char} (h : Pos s i (c :: r)) :
    Pos s (i + bl [c]) r := Pos.append (l := [c]) h

theorem byteAt_add (s : String) (i k : Nat) :
    byteAt s (i + k) = (((bytes s.toList).drop i)[k]?).getD 0 := by
  rw [byteAt_eq, List.getElem?_drop, List.getD_eq_getElem?_getD]

/-- The byte at a position is the first byte of the character there. -/
theorem Pos.byteAt_head {s : String} {i : Nat} {c : Char} {r : List Char}
    (h : Pos s i (c :: r)) : ∃ bs, String.utf8EncodeChar c = byteAt s i :: bs := by
  obtain ⟨b, bs, he⟩ := List.exists_cons_of_ne_nil (enc_ne_nil c)
  refine ⟨bs, ?_⟩
  have := byteAt_add s i 0
  rw [Nat.add_zero, h.drop, bytes_cons, he] at this
  simp only [List.cons_append, List.getElem?_cons_zero, Option.getD_some] at this
  rw [he, this]

theorem Pos.byteAt_ascii {s : String} {i : Nat} {c : Char} {r : List Char}
    (h : Pos s i (c :: r)) (hc : c.toNat < 128) : byteAt s i = c.toNat.toUInt8 := by
  obtain ⟨bs, he⟩ := h.byteAt_head
  rw [enc_ascii hc] at he
  simp only [List.cons.injEq] at he
  exact he.1.symm

theorem Pos.compat {s : String} {i : Nat} {c : Char} {r : List Char} (h : Pos s i (c :: r))
    {P : UInt8 → Bool} {Q : Char → Bool} (hc : Compat P Q) : P (byteAt s i) = Q c := by
  obtain ⟨bs, he⟩ := h.byteAt_head
  exact hc c _ (by rw [he]; exact List.mem_cons_self)

theorem Pos.byteAt_high {s : String} {i : Nat} {c : Char} {r : List Char}
    (h : Pos s i (c :: r)) (hc : 128 ≤ c.toNat) : 128 ≤ (byteAt s i).toNat := by
  obtain ⟨bs, he⟩ := h.byteAt_head
  exact enc_high hc _ (by rw [he]; exact List.mem_cons_self)

theorem Pos.lt {s : String} {i : Nat} {c : Char} {r : List Char} (h : Pos s i (c :: r)) :
    i < s.utf8ByteSize := by
  rw [h.size]; have := @bl_pos c r; omega

theorem Pos.nil {s : String} {i : Nat} (h : Pos s i []) : s.utf8ByteSize = i := by
  rw [h.size]; simp

theorem Pos.skipWs {s : String} {i : Nat} {r : List Char} (h : Pos s i r) :
    OPB.skipWs s i = i + bl (r.takeWhile isBlank) ∧
      Pos s (OPB.skipWs s i) (r.dropWhile isBlank) := by
  have he : OPB.skipWs s i = i + bl (r.takeWhile isBlank) := by
    rw [skipWs_eq, h.drop, takeWhile_bytes compat_ws]; rfl
  refine ⟨he, ?_⟩
  rw [he]
  apply Pos.append
  rw [List.takeWhile_append_dropWhile]; exact h

theorem Pos.lineEnd {s : String} {i : Nat} {r : List Char} (h : Pos s i r) :
    OPB.lineEnd s i = i + bl (r.takeWhile (· != '\n')) := by
  rw [lineEnd_eq, h.drop, takeWhile_bytes compat_lf]; rfl

/-- `pieceEnd` from the byte after the first byte of a non-separator `c`. -/
theorem Pos.pieceEnd {s : String} {i : Nat} {c : Char} {r : List Char} (h : Pos s i (c :: r))
    (hc : isSep c = false) :
    OPB.pieceEnd s (i + 1) = i + bl (c :: r.takeWhile (!isSep ·)) := by
  rw [pieceEnd_eq]
  obtain ⟨b, bs, he⟩ := List.exists_cons_of_ne_nil (enc_ne_nil c)
  have hd : (bytes s.toList).drop (i + 1) = bs ++ bytes r := by
    rw [← List.drop_drop, h.drop, bytes_cons, he]; simp
  rw [hd, List.takeWhile_append_of_pos, takeWhile_bytes compat_sep]
  · have hl := enc_length c
    rw [he, List.length_cons] at hl
    simp only [bl_cons, List.length_append, length_bytes]; omega
  · intro b' hb'
    have := compat_sep c b' (by rw [he]; exact List.mem_cons_of_mem _ hb')
    simp only at this
    rw [this, hc]; rfl

/-! ### Words: the characters of a byte range -/

/-- The byte range `[a, e)` of `s` holds the characters `w`. -/
def WordAt (s : String) (a e : Nat) (w : List Char) : Prop :=
  ∃ post, Pos s a (w ++ post) ∧ e = a + bl w

theorem WordAt.take {s : String} {a e : Nat} {w : List Char} (h : WordAt s a e w) :
    ((bytes s.toList).drop a).take (e - a) = bytes w := by
  obtain ⟨post, hp, rfl⟩ := h
  rw [hp.drop, bytes_append, show a + bl w - a = (bytes w).length by simp, List.take_left]

theorem WordAt.le {s : String} {a e : Nat} {w : List Char} (h : WordAt s a e w) :
    e ≤ (bytes s.toList).length := by
  obtain ⟨post, hp, rfl⟩ := h
  have := hp.len; rw [bl_append] at this; omega

theorem WordAt.cons {s : String} {a e : Nat} {c : Char} {w : List Char}
    (h : WordAt s a e (c :: w)) : WordAt s (a + bl [c]) e w := by
  obtain ⟨post, hp, rfl⟩ := h
  exact ⟨post, Pos.cons hp, by simp; omega⟩

theorem WordAt.pos {s : String} {a e : Nat} {c : Char} {w : List Char}
    (h : WordAt s a e (c :: w)) : ∃ r, Pos s a (c :: r) := by
  obtain ⟨post, hp, _⟩ := h
  exact ⟨w ++ post, hp⟩

theorem WordAt.all {s : String} {a e : Nat} {w : List Char} (h : WordAt s a e w)
    {P : UInt8 → Bool} {Q : Char → Bool} (hc : Compat P Q) :
    (((bytes s.toList).drop a).take (e - a)).all P = w.all Q := by
  rw [h.take, all_bytes hc]

theorem WordAt.allDigits {s : String} {a e : Nat} {w : List Char} (h : WordAt s a e w) :
    OPB.allDigits s a e = w.all Char.isDigit := by
  rw [allDigits_eq s a e h.le, h.all compat_digit]

theorem WordAt.allVarBytes {s : String} {a e : Nat} {w : List Char} (h : WordAt s a e w) :
    OPB.allVarBytes s a e = w.all isVarChar := by
  rw [allVarBytes_eq s a e h.le, h.all compat_var]

theorem WordAt.allLabelBytes {s : String} {a e : Nat} {w : List Char} (h : WordAt s a e w) :
    OPB.allLabelBytes s a e = w.all (fun c => isVarChar c && c != '-') := by
  rw [allLabelBytes_eq s a e h.le, h.all compat_label]

theorem isDigit_ascii {c : Char} (h : c.isDigit) : c.toNat < 128 := by
  rcases Nat.lt_or_ge c.toNat 128 with h' | h'
  · exact h'
  · simp [isDigit_high h'] at h

theorem bytes_ascii : ∀ w : List Char, (∀ c ∈ w, c.toNat < 128) →
    bytes w = w.map fun c => c.toNat.toUInt8
  | [], _ => rfl
  | c :: w, h => by
    rw [bytes_cons, enc_ascii (h c List.mem_cons_self),
      bytes_ascii w fun c hc => h c (List.mem_cons_of_mem _ hc)]
    rfl

theorem WordAt.digitsVal {s : String} {a e : Nat} {w : List Char} (h : WordAt s a e w)
    (hd : w.all Char.isDigit) : OPB.digitsVal s a e 0 = dval w := by
  rw [digitsVal_eq s e h.le, h.take, bytes_ascii w fun c hc =>
    isDigit_ascii (List.all_eq_true.mp hd c hc)]
  have key : ∀ (w : List Char) (acc : Nat), w.all Char.isDigit →
      (w.map fun c => c.toNat.toUInt8).foldl (fun a b => a * 10 + (b - 48).toNat) acc =
        w.foldl (fun n d => 10 * n + (d.toNat - '0'.toNat)) acc := by
    intro w
    induction w with
    | nil => simp
    | cons c w ih =>
      intro acc hw
      simp only [List.all_cons, Bool.and_eq_true] at hw
      simp only [List.map_cons, List.foldl_cons]
      rw [ih _ hw.2]
      congr 1
      have := isDigit_toNat hw.1
      have h0 : '0'.toNat = 48 := rfl
      rw [Nat.mul_comm, h0]
      congr 1
      rw [UInt8.toNat_sub_of_le]
      · simp [Nat.toUInt8, UInt8.toNat_ofNat]; omega
      · rw [UInt8.le_iff_toNat_le]; simp [Nat.toUInt8, UInt8.toNat_ofNat]; omega
  exact key w 0 hd

/-! ### Single bytes against characters -/

theorem ascii_toNat {c : Char} (h : c.toNat < 128) : (c.toNat.toUInt8).toNat = c.toNat := by
  simp [Nat.toUInt8]; omega

/-- The byte at a position and the character there agree below 128, and are
both at least 128 otherwise. -/
theorem Pos.byteNat {s : String} {i : Nat} {c : Char} {r : List Char} (h : Pos s i (c :: r)) :
    ((byteAt s i).toNat = c.toNat ∧ c.toNat < 128) ∨
      (128 ≤ (byteAt s i).toNat ∧ 128 ≤ c.toNat) := by
  rcases Nat.lt_or_ge c.toNat 128 with hc | hc
  · left; rw [h.byteAt_ascii hc, ascii_toNat hc]; exact ⟨rfl, hc⟩
  · right; exact ⟨h.byteAt_high hc, hc⟩

/-- A byte test against an ASCII constant is the test of the character. -/
theorem Pos.byte_beq {s : String} {i : Nat} {c : Char} {r : List Char} (h : Pos s i (c :: r))
    (b : UInt8) (hb : b.toNat < 128) : (byteAt s i == b) = (c.toNat == b.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, ← UInt8.toNat_inj]
  rcases h.byteNat with ⟨h1, _⟩ | ⟨h1, h2⟩ <;> omega

theorem char_eq_iff (c d : Char) : c = d ↔ c.toNat = d.toNat := Char.toNat_inj.symm

theorem natOf?_some {ds : List Char} (h1 : ds ≠ []) (h2 : ds.all Char.isDigit) :
    natOf? ds = some (dval ds) := by
  unfold natOf?
  have : ds.isEmpty = false := by cases ds <;> simp_all
  simp [this, h2, dval]

theorem natOf?_none {ds : List Char} (h : ¬ (ds ≠ [] ∧ ds.all Char.isDigit)) :
    natOf? ds = none := by
  unfold natOf?
  split
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hc
    exact absurd ⟨hc.1, hc.2⟩ h
  · rfl

theorem intOf?_minus (ds : List Char) :
    intOf? ('-' :: ds) = (natOf? ds).map fun (n : Nat) => -(n : Int) := by simp [intOf?]

theorem intOf?_plus (ds : List Char) :
    intOf? ('+' :: ds) = (natOf? ds).map fun (n : Nat) => (n : Int) := by simp [intOf?]

theorem intOf?_other {c : Char} (ds : List Char) (h1 : c ≠ '-') (h2 : c ≠ '+') :
    intOf? (c :: ds) = (natOf? (c :: ds)).map fun (n : Nat) => (n : Int) := by
  unfold intOf?; split <;> simp_all

/-- A digit range: the parser's test and value against `natOf?`. -/
theorem WordAt.digits {s : String} {a e : Nat} {ds : List Char} (h : WordAt s a e ds) :
    (decide (a < e) && OPB.allDigits s a e) = (natOf? ds).isSome ∧
      ∀ n, natOf? ds = some n → OPB.digitsVal s a e 0 = n := by
  cases ds with
  | nil =>
    obtain ⟨post, hp, rfl⟩ := h
    simp [natOf?]
  | cons d ds =>
    have hlt : a < e := by obtain ⟨post, -, rfl⟩ := h; have := @bl_pos d ds; omega
    by_cases hd : (d :: ds).all Char.isDigit
    · rw [natOf?_some (List.cons_ne_nil _ _) hd, h.allDigits, hd]
      simp only [hlt, decide_true, Bool.and_self, Option.isSome_some, Option.some.injEq,
        true_and]
      intro n hn; rw [← hn]; exact h.digitsVal hd
    · rw [natOf?_none (fun h' => hd h'.2), h.allDigits]
      simp [hd]

/-- The sign of an integer token: the digits start, the sign flag and `intOf?`. -/
theorem WordAt.sign {s : String} {a e : Nat} {c : Char} {w : List Char}
    (h : WordAt s a e (c :: w)) : ∃ k ds, WordAt s k e ds ∧ OPB.digitsStart s a = k ∧
      intOf? (c :: w) = (natOf? ds).map
        (fun (n : Nat) => if OPB.isNeg s a then -(n : Int) else (n : Int)) := by
  obtain ⟨r, hp⟩ := h.pos
  have hneg : OPB.isNeg s a = (c.toNat == 45) := hp.byte_beq 45 (by decide)
  have hplus : (byteAt s a == 43) = (c.toNat == 43) := hp.byte_beq 43 (by decide)
  have hminus : (byteAt s a == 45) = (c.toNat == 45) := hp.byte_beq 45 (by decide)
  have hw := h.cons
  by_cases hm : c.toNat = 45
  · have hc : c = '-' := (char_eq_iff _ _).mpr hm
    subst hc
    rw [bl_ascii (by decide)] at hw
    refine ⟨a + 1, w, hw, ?_, ?_⟩
    · simp only [OPB.digitsStart, hminus, hm]; rfl
    · rw [intOf?_minus, hneg]; rfl
  · by_cases hp2 : c.toNat = 43
    · have hc : c = '+' := (char_eq_iff _ _).mpr hp2
      subst hc
      rw [bl_ascii (by decide)] at hw
      refine ⟨a + 1, w, hw, ?_, ?_⟩
      · simp only [OPB.digitsStart, hplus, hp2]; simp
      · rw [intOf?_plus, hneg]; simp
    · have h1 : c ≠ '-' := fun hc => hm (by rw [hc]; rfl)
      have h2 : c ≠ '+' := fun hc => hp2 (by rw [hc]; rfl)
      refine ⟨a, c :: w, h, ?_, ?_⟩
      · simp only [OPB.digitsStart, hplus, hminus]; simp [hm, hp2]
      · rw [intOf?_other w h1 h2, hneg]; simp [hm]

/-- The parser's integer token test and value against `intOf?`. -/
theorem WordAt.int {s : String} {a e : Nat} {w : List Char} (h : WordAt s a e w) :
    OPB.isInt s a e = (intOf? w).isSome ∧
    ∀ v, intOf? w = some v →
      v = if OPB.isNeg s a then -(OPB.digitsVal s (OPB.digitsStart s a) e 0 : Int)
          else (OPB.digitsVal s (OPB.digitsStart s a) e 0 : Int) := by
  cases w with
  | nil =>
    obtain ⟨post, hp, rfl⟩ := h
    have hn : intOf? [] = none := by simp [intOf?, natOf?]
    rw [hn]
    refine ⟨?_, fun v hv => by simp at hv⟩
    simp only [OPB.isInt, OPB.digitsStart, Option.isSome_none]
    split <;> simp <;> intro h <;> omega
  | cons c w =>
    obtain ⟨k, ds, hw, hk, hi⟩ := h.sign
    obtain ⟨h1, h2⟩ := hw.digits
    refine ⟨?_, fun v hv => ?_⟩
    · simp only [OPB.isInt, hk, hi, Option.isSome_map, h1]
    · rw [hi] at hv
      obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp hv
      rw [hk, h2 n hn]

/-! ### Literals -/

theorem isVarStart_ascii {c : Char} (h : isVarStart c) : c.toNat < 128 := by
  rcases Nat.lt_or_ge c.toNat 128 with h' | h'
  · exact h'
  · simp [isVarStart_high h'] at h

theorem WordAt.nil {s : String} {a e : Nat} (h : WordAt s a e []) : e = a := by
  obtain ⟨_, _, rfl⟩ := h; simp

/-- The parser's test for `x0`, `x01`, ... against `isZeroXName`. -/
theorem WordAt.isZeroX {s : String} {k e : Nat} {c d : Char} {ds : List Char}
    (h : WordAt s k e (c :: d :: ds)) : OPB.isZeroX s k e = isZeroXName (c :: d :: ds) := by
  obtain ⟨r, hp⟩ := h.pos
  have hbx : (byteAt s k == 120) = (c.toNat == 120) := hp.byte_beq 120 (by decide)
  show (byteAt s (k + 1) == 48 && byteAt s k == 120 && OPB.allDigits s (k + 2) e) = _
  rw [Bool.and_comm (byteAt s (k + 1) == 48)]
  rw [hbx]
  by_cases hc : c = 'x'
  · subst hc
    have h1 := h.cons
    rw [bl_ascii (by decide)] at h1
    obtain ⟨r1, hp1⟩ := h1.pos
    have hb0 : (byteAt s (k + 1) == 48) = (d.toNat == 48) := hp1.byte_beq 48 (by decide)
    rw [hb0]
    by_cases hd : d = '0'
    · subst hd
      have h2 := h1.cons
      rw [bl_ascii (by decide)] at h2
      rw [show k + 2 = k + 1 + 1 by omega, h2.allDigits]
      rfl
    · have hd' : (d.toNat == 48) = false := by
        simp only [beq_eq_false_iff_ne]; intro h'; exact hd ((char_eq_iff _ _).mpr h')
      rw [hd']
      unfold isZeroXName
      split
      · rename_i heq; simp only [List.cons.injEq] at heq; exact absurd heq.2.1 hd
      · rfl
  · have hc' : (c.toNat == 120) = false := by
      simp only [beq_eq_false_iff_ne]; intro h'; exact hc ((char_eq_iff _ _).mpr h')
    rw [hc']
    unfold isZeroXName
    split
    · rename_i heq; simp only [List.cons.injEq] at heq; exact absurd heq.1 hc
    · rfl

theorem WordAt.isVar_eq {s : String} {k e : Nat} {v : List Char} (h : WordAt s k e v) :
    OPB.isVar s k e = OPBSpec.isVar v := by
  cases v with
  | nil =>
    have := h.nil; subst this
    simp [OPB.isVar, OPBSpec.isVar]; intro h; omega
  | cons c vs =>
    obtain ⟨r, hp⟩ := h.pos
    have hs : startB (byteAt s k) = isVarStart c := hp.compat compat_start
    show (decide (k + 2 ≤ e) && startB (byteAt s k) && OPB.allVarBytes s (k + 1) e &&
      !OPB.isZeroX s k e) = _
    rw [hs]
    cases hc : isVarStart c
    · cases vs <;> simp [OPBSpec.isVar, hc]
    · have ha := isVarStart_ascii hc
      have hw := h.cons
      rw [bl_ascii ha] at hw
      rw [hw.allVarBytes]
      cases vs with
      | nil =>
        obtain ⟨post, _, he⟩ := h
        simp [utf8Size_one ha] at he
        simp [OPBSpec.isVar]; omega
      | cons d ds =>
        rw [h.isZeroX]
        obtain ⟨post, _, he⟩ := h
        simp [utf8Size_one ha] at he
        have := Char.utf8Size_pos d
        simp only [OPBSpec.isVar, hc, Bool.true_and]
        rw [decide_eq_true (by omega : k + 2 ≤ e)]
        simp only [Bool.true_and]

theorem litOf?_tilde (v : List Char) :
    litOf? ('~' :: v) = if isVar v then some (true, String.ofList v) else none := by
  simp [litOf?]

theorem litOf?_other {c : Char} (v : List Char) (h : c ≠ '~') :
    litOf? (c :: v) = if isVar (c :: v) then some (false, String.ofList (c :: v)) else none := by
  unfold litOf?; split <;> simp_all

/-- The parser's literal test against `litOf?`: `~` decides the negation, the
variable is the rest. -/
theorem WordAt.lit {s : String} {a e : Nat} {l : List Char} (h : WordAt s a e l) :
    OPB.isVar s (if byteAt s a == 126 then a + 1 else a) e = (litOf? l).isSome ∧
    ∀ n x, litOf? l = some (n, x) → (byteAt s a == 126) = n ∧
      ∃ v, x = String.ofList v ∧ isVar v ∧
        WordAt s (if byteAt s a == 126 then a + 1 else a) e v := by
  cases l with
  | nil =>
    have := h.nil; subst this
    have hn : litOf? [] = none := by simp [litOf?, isVar]
    rw [hn]
    refine ⟨?_, fun n x hx => by simp at hx⟩
    simp only [OPB.isVar, Option.isSome_none]
    split <;> simp <;> intro h <;> omega
  | cons c v =>
    obtain ⟨r, hp⟩ := h.pos
    have ht : (byteAt s a == 126) = (c.toNat == 126) := hp.byte_beq 126 (by decide)
    by_cases hc : c.toNat = 126
    · have hc' : c = '~' := (char_eq_iff _ _).mpr hc
      subst hc'
      have hw := h.cons
      rw [bl_ascii (by decide)] at hw
      have hb : (byteAt s a == 126) = true := by rw [ht]; rfl
      simp only [hb, ite_true]
      rw [litOf?_tilde, hw.isVar_eq]
      refine ⟨by split <;> simp_all, fun n x hx => ?_⟩
      split at hx
      · simp only [Option.some.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        exact ⟨rfl, v, rfl, by assumption, hw⟩
      · simp at hx
    · have hc' : c ≠ '~' := fun h' => hc (by rw [h']; rfl)
      have hb : (byteAt s a == 126) = false := by rw [ht]; simp [hc]
      simp only [hb, Bool.false_eq_true, ite_false]
      rw [litOf?_other v hc', h.isVar_eq]
      refine ⟨by split <;> simp_all, fun n x hx => ?_⟩
      split at hx
      · simp only [Option.some.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        exact ⟨rfl, c :: v, rfl, by assumption, h⟩
      · simp at hx

theorem isVar_ascii : ∀ {v : List Char}, isVar v → ∀ c ∈ v, c.toNat < 128
  | c :: d :: ds, h, x, hx => by
    simp only [isVar, Bool.and_eq_true, List.all_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact isVarStart_ascii h.1.1
    · have := h.1.2 x hx
      rcases Nat.lt_or_ge x.toNat 128 with h' | h'
      · exact h'
      · simp [isVarChar_high h'] at this

/-- The parser's `x<N>` test and index against `xIndex?`. -/
theorem WordAt.xvar {s : String} {k e : Nat} {v : List Char} (h : WordAt s k e v)
    (hv : isVar v) :
    OPB.isXVar s k e = (xIndex? (String.ofList v)).isSome ∧
      ∀ i, xIndex? (String.ofList v) = some i → OPB.digitsVal s (k + 1) e 0 - 1 = i := by
  match v, hv with
  | c :: d :: ds, hv =>
    have ha := isVar_ascii hv
    have hc := ha c List.mem_cons_self
    have hd := ha d (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨r, hp⟩ := h.pos
    have h1 := h.cons
    rw [bl_ascii hc] at h1
    obtain ⟨r1, hp1⟩ := h1.pos
    have h2 := h1.cons
    rw [bl_ascii hd] at h2
    have hbx : (byteAt s k == 120) = (c.toNat == 120) := hp.byte_beq 120 (by decide)
    have hb1 := hp1.byteAt_ascii hd
    have e1 : decide (d.toNat.toUInt8 ≥ 49) = decide ('1' ≤ d) := by
      apply decide_eq_decide.mpr
      show (49 : UInt8) ≤ d.toNat.toUInt8 ↔ '1'.val ≤ d.val
      rw [UInt8.le_iff_toNat_le, UInt32.le_iff_toNat_le, ascii_toNat hd]; exact Iff.rfl
    have e2 : decide (d.toNat.toUInt8 ≤ 57) = decide (d ≤ '9') := by
      apply decide_eq_decide.mpr
      show d.toNat.toUInt8 ≤ (57 : UInt8) ↔ d.val ≤ '9'.val
      rw [UInt8.le_iff_toNat_le, UInt32.le_iff_toNat_le, ascii_toNat hd]; exact Iff.rfl
    have hL : OPB.isXVar s k e =
        ((c.toNat == 120) && (decide ('1' ≤ d) && (decide (d ≤ '9') && ds.all Char.isDigit))) := by
      show (byteAt s k == 120 && decide (byteAt s (k + 1) ≥ 49) &&
        decide (byteAt s (k + 1) ≤ 57) && OPB.allDigits s (k + 2) e) = _
      rw [hbx, hb1, show k + 2 = k + 1 + 1 by omega, h2.allDigits, e1, e2]
      simp only [Bool.and_assoc]
    rw [hL]
    by_cases hx : c = 'x'
    · subst hx
      have hxi : xIndex? (String.ofList ('x' :: d :: ds)) =
          if (decide ('1' ≤ d) && decide (d ≤ '9')) = true then
            (natOf? (d :: ds)).map (· - 1) else none := by
        simp [xIndex?]
      rw [hxi]
      simp only [show ('x'.toNat == 120) = true from rfl, Bool.true_and]
      by_cases hr : (decide ('1' ≤ d) && decide (d ≤ '9')) = true
      · rw [ite_eq_left hr]
        have hr' := hr
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hr'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
        have hdig : d.isDigit := by
          simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨Nat.le_trans (by decide) hr'.1, Nat.le_trans hr'.2 (by decide)⟩
        by_cases hds : ds.all Char.isDigit
        · rw [natOf?_some (List.cons_ne_nil _ _) (by simp [hdig, hds])]
          refine ⟨by simp [hr', hds], fun i hi => ?_⟩
          simp only [Option.map_some, Option.some.injEq] at hi
          rw [← hi, h1.digitsVal (by simp [hdig, hds])]
        · rw [natOf?_none (fun h' => hds (by simp_all))]
          simp [hds]
      · rw [ite_eq_right hr]
        simp only [Bool.not_eq_true] at hr
        refine ⟨?_, fun i hi => by simp at hi⟩
        simp only [Option.isSome_none, Bool.and_eq_false_iff]
        simp only [Bool.and_eq_false_iff] at hr
        rcases hr with hr | hr
        · left; exact hr
        · right; left; exact hr
    · have hx' : (c.toNat == 120) = false := by
        simp only [beq_eq_false_iff_ne]; intro h'; exact hx ((char_eq_iff _ _).mpr h')
      have hxi : xIndex? (String.ofList (c :: d :: ds)) = none := by
        unfold xIndex?
        simp only [String.toList_ofList]
        split
        · rename_i heq; simp only [List.cons.injEq] at heq; exact absurd heq.1 hx
        · rfl
      rw [hx', hxi]
      simp

/-! ### Extracting the name -/

theorem go₂_eq : ∀ (w post : List Char) (i : Nat),
    String.Pos.Raw.extract.go₂ (w ++ post) ⟨i⟩ ⟨i + bl w⟩ = w
  | [], post, i => by
    cases post with
    | nil => rfl
    | cons c cs => simp [String.Pos.Raw.extract.go₂]
  | c :: w, post, i => by
    rw [List.cons_append, String.Pos.Raw.extract.go₂.eq_2]
    have := Char.utf8Size_pos c
    rw [ite_eq_right (by simp only [bl_cons, String.Pos.Raw.mk.injEq]; omega)]
    congr 1
    have := go₂_eq w post (i + c.utf8Size)
    rw [show i + bl (c :: w) = i + c.utf8Size + bl w by simp; omega]
    exact this

theorem go₁_eq : ∀ (pre rest : List Char) (i : Nat) (e : String.Pos.Raw), rest ≠ [] →
    String.Pos.Raw.extract.go₁ (pre ++ rest) ⟨i⟩ ⟨i + bl pre⟩ e =
      String.Pos.Raw.extract.go₂ rest ⟨i + bl pre⟩ e
  | [], rest, i, e, h => by
    obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil h
    simp [String.Pos.Raw.extract.go₁]
  | c :: pre, rest, i, e, h => by
    rw [List.cons_append, String.Pos.Raw.extract.go₁.eq_2]
    have := Char.utf8Size_pos c
    rw [ite_eq_right (by simp only [bl_cons, String.Pos.Raw.mk.injEq]; omega)]
    have := go₁_eq pre rest (i + c.utf8Size) e h
    rw [show i + bl (c :: pre) = i + c.utf8Size + bl pre by simp; omega]
    exact this

theorem WordAt.text {s : String} {a e : Nat} {w : List Char} (h : WordAt s a e w)
    (hw : w ≠ []) : OPB.text s a e = String.ofList w := by
  obtain ⟨post, ⟨pre, hs, hpre⟩, rfl⟩ := h
  obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hw
  have := @bl_pos c cs
  show (if a ≥ a + bl (c :: cs) then "" else
    String.ofList (String.Pos.Raw.extract.go₁ s.toList 0 ⟨a⟩ ⟨a + bl (c :: cs)⟩)) = _
  rw [ite_eq_right (by omega), hs, ← hpre]
  have := go₁_eq pre ((c :: cs) ++ post) 0 ⟨bl pre + bl (c :: cs)⟩ (by simp)
  simp only [Nat.zero_add] at this
  rw [show (0 : String.Pos.Raw) = ⟨0⟩ from rfl, this, go₂_eq]

/-! ### Labels, `min:`/`max:`, CRs at the end of a piece -/

theorem WordAt.label {s : String} {a e : Nat} {w : List Char} (h : WordAt s a e ('@' :: w)) :
    OPB.isLabel s a e = isLabel ('@' :: w) := by
  obtain ⟨r, hp⟩ := h.pos
  have hb : (byteAt s a == 64) = true := by rw [hp.byte_beq 64 (by decide)]; rfl
  have hw := h.cons
  rw [bl_ascii (by decide)] at hw
  show (decide (a + 2 ≤ e) && byteAt s a == 64 && OPB.allLabelBytes s (a + 1) e) = _
  rw [hb, hw.allLabelBytes]
  obtain ⟨post, _, he⟩ := hw
  cases w with
  | nil => simp at he; simp [isLabel]; omega
  | cons c cs =>
    have := Char.utf8Size_pos c
    simp at he
    simp [isLabel]; omega

theorem Pos.byteAt_mem {s : String} {i : Nat} {c : Char} {r : List Char} (h : Pos s i (c :: r))
    {j : Nat} (hj : j < c.utf8Size) : byteAt s (i + j) ∈ String.utf8EncodeChar c := by
  rw [byteAt_add, h.drop, bytes_cons, List.getElem?_append_left (by rw [enc_length]; exact hj)]
  rw [List.getElem?_eq_getElem (by rw [enc_length]; exact hj), Option.getD_some]
  exact List.getElem_mem _

theorem WordAt.byteAt_idx {s : String} {a e : Nat} {w : List Char} (h : WordAt s a e w)
    {j : Nat} (hj : j < bl w) : byteAt s (a + j) = (bytes w)[j]'(by rw [length_bytes]; exact hj) := by
  rw [byteAt_add, ← List.getElem?_take_of_lt (show j < e - a by obtain ⟨_, _, rfl⟩ := h; omega),
    h.take, List.getElem?_eq_getElem, Option.getD_some]

theorem bytes_inj_ascii : ∀ (w : List Char) (bs : List UInt8), bytes w = bs →
    (∀ b ∈ bs, b.toNat < 128) → w = bs.map fun b => Char.ofNat b.toNat
  | [], bs, h, _ => by rw [bytes_nil] at h; subst h; rfl
  | c :: w, bs, h, hb => by
    rw [bytes_cons] at h
    rcases Nat.lt_or_ge c.toNat 128 with hc | hc
    · rw [enc_ascii hc] at h
      rw [← h] at hb ⊢
      simp only [List.cons_append, List.map_cons, List.cons.injEq]
      refine ⟨?_, bytes_inj_ascii w _ rfl fun b h' => hb b (List.mem_cons_of_mem _ h')⟩
      rw [ascii_toNat hc, Char.ofNat_toNat]
    · obtain ⟨b, bs', he⟩ := List.exists_cons_of_ne_nil (enc_ne_nil c)
      have h1 := enc_high hc b (by rw [he]; exact List.mem_cons_self)
      have h2 := hb b (by rw [← h, he]; exact List.mem_cons_self)
      omega

theorem WordAt.minMax {s : String} {a e : Nat} {w : List Char} (h : WordAt s a e w) :
    OPB.minMax? s a e = if w = ['m', 'i', 'n', ':'] then some false
      else if w = ['m', 'a', 'x', ':'] then some true else none := by
  by_cases hm : w = ['m', 'i', 'n', ':']
  · subst hm
    have he : e = a + bl ['m', 'i', 'n', ':'] := by obtain ⟨_, _, he⟩ := h; exact he
    have hbl : bl ['m', 'i', 'n', ':'] = 4 := by decide
    have b0 := h.byteAt_idx (j := 0) (by rw [hbl]; omega)
    have b1 := h.byteAt_idx (j := 1) (by rw [hbl]; omega)
    have b2 := h.byteAt_idx (j := 2) (by rw [hbl]; omega)
    have b3 := h.byteAt_idx (j := 3) (by rw [hbl]; omega)
    rw [hbl] at he
    simp only [Nat.add_zero] at b0
    unfold OPB.minMax?
    rw [b0, b1, b2, b3, he]
    have hbytes : bytes ['m', 'i', 'n', ':'] = [109, 105, 110, 58] := by decide
    simp [hbytes]
  · by_cases hM : w = ['m', 'a', 'x', ':']
    · subst hM
      have he : e = a + bl ['m', 'a', 'x', ':'] := by obtain ⟨_, _, he⟩ := h; exact he
      have hbl : bl ['m', 'a', 'x', ':'] = 4 := by decide
      have b0 := h.byteAt_idx (j := 0) (by rw [hbl]; omega)
      have b1 := h.byteAt_idx (j := 1) (by rw [hbl]; omega)
      have b2 := h.byteAt_idx (j := 2) (by rw [hbl]; omega)
      have b3 := h.byteAt_idx (j := 3) (by rw [hbl]; omega)
      rw [hbl] at he
      simp only [Nat.add_zero] at b0
      unfold OPB.minMax?
      rw [b0, b1, b2, b3, he]
      have hbytes : bytes ['m', 'a', 'x', ':'] = [109, 97, 120, 58] := by decide
      simp [hbytes]
    · rw [ite_eq_right hm, ite_eq_right hM]
      unfold OPB.minMax?
      split
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨he, h0⟩, h3⟩ := hc
        have hbl : bl w = 4 := by obtain ⟨_, _, he'⟩ := h; omega
        have hb : bytes w = [byteAt s a, byteAt s (a + 1), byteAt s (a + 2), byteAt s (a + 3)] := by
          apply List.ext_getElem (by simp [hbl])
          intro j h1 h2
          simp only [length_bytes, hbl] at h1
          rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
          · have := h.byteAt_idx (j := 0) (by omega); simp only [Nat.add_zero] at this
            rw [this]; rfl
          · rw [h.byteAt_idx (j := 1) (by omega)]; rfl
          · rw [h.byteAt_idx (j := 2) (by omega)]; rfl
          · rw [h.byteAt_idx (j := 3) (by omega)]; rfl
        rw [h0, h3] at hb
        dsimp only
        split
        · rename_i hi
          simp only [Bool.and_eq_true, beq_iff_eq] at hi
          rw [hi.1, hi.2] at hb
          exact absurd (bytes_inj_ascii w _ hb (by decide)) hm
        · split
          · rename_i hi
            simp only [Bool.and_eq_true, beq_iff_eq] at hi
            rw [hi.1, hi.2] at hb
            exact absurd (bytes_inj_ascii w _ hb (by decide)) hM
          · rfl
      · rfl

theorem dropEndCR_concat (q : List Char) (c : Char) :
    dropEndCR (q ++ [c]) = if c = '\r' then dropEndCR q else q ++ [c] := by
  unfold dropEndCR
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.dropWhile_cons]
  by_cases hc : c = '\r'
  · simp [hc]
  · simp [hc]

/-- `trimCR` drops the CRs at the end of a word. -/
theorem WordAt.trimCR : ∀ (n : Nat) {s : String} {a e : Nat} {p : List Char}, p.length = n →
    WordAt s a e p → OPB.trimCR s a e = a + bl (dropEndCR p)
  | n, s, a, e, p, hn, h => by
    rcases List.eq_nil_or_concat p with rfl | ⟨q, c, rfl⟩
    · have := h.nil; subst this
      rw [OPB.trimCR]; simp [dropEndCR]
    · obtain ⟨post, hp, rfl⟩ := h
      have hcs := Char.utf8Size_pos c
      rw [OPB.trimCR, dite_eq_left (by simp; omega)]
      rw [List.concat_eq_append, dropEndCR_concat]
      have hp' : Pos s (a + bl q) (c :: post) := by
        apply Pos.append; simpa using hp
      have hidx : a + bl (q ++ [c]) - 1 = a + bl q + (c.utf8Size - 1) := by simp; omega
      rw [hidx]
      have hmem := hp'.byteAt_mem (j := c.utf8Size - 1) (by omega)
      by_cases hc : c = '\r'
      · subst hc
        have hb : (byteAt s (a + bl q + ('\r'.utf8Size - 1)) == 13) = true := by
          rw [enc_ascii (by decide)] at hmem
          simp only [List.mem_singleton] at hmem
          rw [hmem]; rfl
        rw [ite_eq_left hb, ite_eq_left rfl]
        have hq : WordAt s a (a + bl q) q := ⟨'\r' :: post, by simpa using hp, rfl⟩
        rw [show '\r'.utf8Size = 1 from utf8Size_one (by decide), Nat.sub_self, Nat.add_zero]
        exact WordAt.trimCR q.length rfl hq
      · have hb : (byteAt s (a + bl q + (c.utf8Size - 1)) == 13) = false := by
          rcases Nat.lt_or_ge c.toNat 128 with ha | ha
          · rw [enc_ascii ha] at hmem
            simp only [List.mem_singleton] at hmem
            rw [hmem]
            apply beq_eq_false_iff_ne.mpr
            intro h13
            have := congrArg UInt8.toNat h13
            rw [ascii_toNat ha] at this
            exact hc ((char_eq_iff _ _).mpr this)
          · have := enc_high ha _ hmem
            apply beq_eq_false_iff_ne.mpr
            intro h13; rw [h13] at this; simp at this
        rw [ite_eq_right (by simp [hb]), ite_eq_right hc]
termination_by n => n
decreasing_by simp at hn; omega

/-! ## §C Tokens -/

/-- The relation of `readTok`'s code. -/
def relOf (k : Nat) : Rel := if k == 0 then .ge else if k == 1 then .le else .eq

/-- Reading tokens with `readTok` from byte `i` gives the tokens `ts`, then the
end of the line at `p`. -/
inductive Reads (s : String) : Nat → List Token → Nat → Prop
  | eol {i p : Nat} : OPB.readTok s i = .eol p → Reads s i [] p
  | semi {i j p : Nat} {ts : List Token} : OPB.readTok s i = .semi j → Reads s j ts p →
      Reads s i (.semi :: ts) p
  | word {i a e j p : Nat} {w : List Char} {ts : List Token} : OPB.readTok s i = .word a e j →
      WordAt s a e w → w ≠ [] → Reads s j ts p → Reads s i (.word w :: ts) p
  | rel0 {i k ra e j p : Nat} {ts : List Token} : OPB.readTok s i = .rel k ra e j → ra = e →
      Reads s j ts p → Reads s i (.rel (relOf k) :: ts) p
  | rel1 {i k ra e j p : Nat} {w : List Char} {ts : List Token} :
      OPB.readTok s i = .rel k ra e j → WordAt s ra e w → w ≠ [] → Reads s j ts p →
      Reads s i (.rel (relOf k) :: .word w :: ts) p

/-- The line `l` starts at byte `i` and ends at the end of the text or at an LF. -/
def LineAt (s : String) (i : Nat) (l : List Char) : Prop :=
  ∃ rest, Pos s i (l ++ rest) ∧ (∀ x, rest.head? = some x → x = '\n') ∧ '\n' ∉ l

theorem classify_ge (w : List Char) :
    classify ('>' :: '=' :: w) = .rel .ge :: (if w.isEmpty then [] else [.word w]) := by
  simp [classify]

theorem classify_le (w : List Char) :
    classify ('<' :: '=' :: w) = .rel .le :: (if w.isEmpty then [] else [.word w]) := by
  simp [classify]

theorem classify_eq (w : List Char) :
    classify ('=' :: w) = .rel .eq :: (if w.isEmpty then [] else [.word w]) := by
  simp [classify]

theorem classify_word (c : Char) (q : List Char) (h1 : ¬ (c = '>' ∧ q.head? = some '='))
    (h2 : ¬ (c = '<' ∧ q.head? = some '=')) (h3 : c ≠ '=') :
    classify (c :: q) = [.word (c :: q)] := by
  unfold classify; split <;> simp_all

theorem dropEndCR_cons {c : Char} (hc : c ≠ '\r') (q : List Char) :
    dropEndCR (c :: q) = c :: dropEndCR q := by
  unfold dropEndCR
  rw [List.reverse_cons, List.dropWhile_append]
  split
  · rename_i h
    simp only [List.isEmpty_iff] at h
    rw [h]; simp [hc]
  · simp

theorem dropEndCR_suffix (p : List Char) : ∃ t, p = dropEndCR p ++ t := by
  refine ⟨(p.reverse.takeWhile (· == '\r')).reverse, ?_⟩
  have := List.takeWhile_append_dropWhile (p := (· == '\r')) (l := p.reverse)
  unfold dropEndCR
  rw [← List.reverse_append, this, List.reverse_reverse]

/-- `readTok` after its blanks. -/
def readTokAt (s : String) (i : Nat) : OPB.Tok :=
  if i < s.utf8ByteSize then
    let b := byteAt s i
    if b == 10 then .eol i
    else if b == 59 then .semi (i + 1)
    else
      let j := OPB.pieceEnd s (i + 1)
      let e := OPB.trimCR s i j
      if (b == 62 || b == 60) && i + 1 < e && byteAt s (i + 1) == 61 then
        .rel (if b == 62 then 0 else 1) (i + 2) e j
      else if b == 61 then .rel 2 (i + 1) e j
      else .word i e j
  else .eol i

theorem readTok_eq (s : String) (i : Nat) : OPB.readTok s i = readTokAt s (OPB.skipWs s i) := rfl

theorem dropWhile_head_ne {p : Char → Bool} {l : List Char} {c : Char} {r : List Char}
    (h : l.dropWhile p = c :: r) : p c = false := by
  have := List.head_dropWhile_not p (l := l) (by rw [h]; simp)
  simpa [h] using this

theorem mem_of_dropWhile {p : Char → Bool} {l : List Char} {c : Char} {r : List Char}
    (h : l.dropWhile p = c :: r) : ∀ x ∈ c :: r, x ∈ l := fun x hx =>
  (List.dropWhile_suffix p).subset (by rw [h]; exact hx)

/-- **Tokens of a line**: from the start of a line, `readTok` reads the
specification tokens of the line, then the end of the line. -/
theorem reads_tokens : ∀ (n : Nat) {s : String} {i : Nat} {l : List Char}, l.length = n →
    LineAt s i l → Reads s i (tokens l) (i + bl l)
  | n, s, i, l, hn, ⟨rest, hp, hrest, hlf⟩ => by
    have hstopB : ∀ x, rest.head? = some x → isBlank x = false := fun x hx => by
      rw [hrest x hx]; rfl
    have hstopS : ∀ x, rest.head? = some x → (!isSep x) = false := fun x hx => by
      rw [hrest x hx]; rfl
    obtain ⟨hsk, hpsk⟩ := hp.skipWs
    rw [takeWhile_append_stop hstopB] at hsk
    rw [dropWhile_append_stop hstopB] at hpsk
    have hl := List.takeWhile_append_dropWhile (p := isBlank) (l := l)
    rw [tokens]
    split
    · rename_i hd
      rw [hd, List.nil_append] at hpsk
      have hb : l.takeWhile isBlank = l := by rw [hd, List.append_nil] at hl; exact hl
      rw [hb] at hsk
      apply Reads.eol
      rw [readTok_eq, hsk]
      rw [hsk] at hpsk
      cases rest with
      | nil =>
        simp only [readTokAt, hpsk.nil, Nat.lt_irrefl, ite_false]
      | cons x r' =>
        have hx : x = '\n' := hrest x rfl
        subst hx
        have h10 : (byteAt s (i + bl l) == 10) = true := by
          rw [hpsk.byte_beq 10 (by decide)]; rfl
        simp only [readTokAt, hpsk.lt, ite_true, h10]
    · rename_i c r hd
      have hcb : isBlank c = false := dropWhile_head_ne hd
      have hmem := mem_of_dropWhile hd
      have hclf : c ≠ '\n' := fun h' => hlf (h' ▸ hmem c List.mem_cons_self)
      have hrlf : '\n' ∉ r := fun h' => hlf (hmem _ (List.mem_cons_of_mem _ h'))
      rw [hd] at hpsk hl
      generalize l.takeWhile isBlank = b at hsk hl
      have hpos : Pos s (i + bl b) (c :: (r ++ rest)) := by rw [← hsk]; simpa using hpsk
      have h10 : (byteAt s (i + bl b) == 10) = false := by
        rw [hpos.byte_beq 10 (by decide)]
        simp only [beq_eq_false_iff_ne]; intro h'; exact hclf ((char_eq_iff _ _).mpr h')
      have h59 : (byteAt s (i + bl b) == 59) = (c == ';') := by
        rw [hpos.byte_beq 59 (by decide)]
        apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, char_eq_iff]; exact Iff.rfl
      have hbl : bl l = bl b + bl (c :: r) := by rw [← hl, bl_append]
      have hlen : r.length < n := by
        rw [← hn, ← hl, List.length_append, List.length_cons]; omega
      split
      · -- `;`
        rename_i hsemi
        have hc : c = ';' := by simpa using hsemi
        subst hc
        have hp1 : Pos s (i + bl b + 1) (r ++ rest) := by
          have := Pos.cons hpos; rwa [bl_ascii (by decide)] at this
        have ih := reads_tokens r.length rfl ⟨rest, hp1, hrest, hrlf⟩
        refine Reads.semi ?_ (by
          rw [hbl]
          simpa [bl_ascii, Nat.add_assoc, show ';'.utf8Size = 1 by decide] using ih)
        rw [readTok_eq, hsk]
        simp only [readTokAt, hpos.lt, ite_true, h10, h59, Bool.false_eq_true, ite_false]
        rfl
      · -- a piece
        rename_i hsemi
        have hcsemi : c ≠ ';' := by simpa using hsemi
        have hcsep : isSep c = false := by
          simp only [isBlank, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hcb
          simp only [isSep, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          exact ⟨⟨⟨hcb.1.1, hcb.1.2⟩, hcsemi⟩, hclf⟩
        have hcr : c ≠ '\r' := by
          simp only [isBlank, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hcb; exact hcb.2
        generalize hi' : i + bl b = i' at hpos h10 h59
        obtain ⟨piece, hpiece⟩ : ∃ p, p = c :: r.takeWhile (!isSep ·) := ⟨_, rfl⟩
        obtain ⟨r2, hr2⟩ : ∃ p, p = r.dropWhile (!isSep ·) := ⟨_, rfl⟩
        have hr : r = r.takeWhile (!isSep ·) ++ r2 := by
          rw [hr2]; exact (List.takeWhile_append_dropWhile).symm
        have hj : OPB.pieceEnd s (i' + 1) = i' + bl piece := by
          rw [hpos.pieceEnd hcsep, takeWhile_append_stop hstopS, hpiece]
        have hpp : Pos s i' (piece ++ (r2 ++ rest)) := by
          have := hpos; rw [hr] at this; simpa [hpiece] using this
        have hw : WordAt s i' (i' + bl piece) piece := ⟨r2 ++ rest, hpp, rfl⟩
        have he := WordAt.trimCR _ rfl hw
        obtain ⟨q, hq⟩ : ∃ p, p = dropEndCR (r.takeWhile (!isSep ·)) := ⟨_, rfl⟩
        have hp' : dropEndCR piece = c :: q := by rw [hpiece, hq]; exact dropEndCR_cons hcr _
        rw [hp'] at he
        have hw' : WordAt s i' (i' + bl (c :: q)) (c :: q) := by
          obtain ⟨t, ht⟩ := dropEndCR_suffix piece
          rw [hp'] at ht
          refine ⟨t ++ (r2 ++ rest), ?_, rfl⟩
          have := hpp; rw [ht] at this; simpa using this
        have hl2 : LineAt s (i' + bl piece) r2 :=
          ⟨rest, Pos.append hpp, hrest, fun h' => hrlf (hr ▸ List.mem_append_right _ h')⟩
        have _hlen2 : r2.length < n := by
          have := (List.dropWhile_suffix (p := (!isSep ·)) (l := r)).length_le
          rw [← hr2] at this; omega
        have ih := reads_tokens r2.length rfl hl2
        have hend : i' + bl piece + bl r2 = i + bl l := by
          have hblr : bl r = bl (r.takeWhile (!isSep ·)) + bl r2 := by rw [← bl_append, ← hr]
          rw [← hi', hbl, hpiece]; simp only [bl_cons]; omega
        rw [hend] at ih
        have hrt : OPB.readTok s i = (let b := byteAt s i'
            if (b == 62 || b == 60) && i' + 1 < i' + bl (c :: q) && byteAt s (i' + 1) == 61 then
              OPB.Tok.rel (if b == 62 then 0 else 1) (i' + 2) (i' + bl (c :: q)) (i' + bl piece)
            else if b == 61 then .rel 2 (i' + 1) (i' + bl (c :: q)) (i' + bl piece)
            else .word i' (i' + bl (c :: q)) (i' + bl piece)) := by
          rw [readTok_eq, hsk, hi']
          simp only [readTokAt, hpos.lt, ite_true, h10, h59, hsemi, Bool.false_eq_true, ite_false,
            hj, he]
        have h62 : (byteAt s i' == 62) = (c.toNat == 62) := hpos.byte_beq 62 (by decide)
        have h60 : (byteAt s i' == 60) = (c.toNat == 60) := hpos.byte_beq 60 (by decide)
        have h61 : (byteAt s i' == 61) = (c.toNat == 61) := hpos.byte_beq 61 (by decide)
        rw [← hpiece, hp', ← hr2]
        by_cases c62 : c.toNat = 62 ∨ c.toNat = 60
        · have hca : c.toNat < 128 := by omega
          have hw1 := hw'.cons
          rw [bl_ascii hca] at hw1
          have hge : (c.toNat == 62 || c.toNat == 60) = true := by
            rcases c62 with h | h <;> simp [h]
          by_cases hq1 : ∃ w, q = '=' :: w
          · obtain ⟨w, rfl⟩ := hq1
            obtain ⟨r3, hp3⟩ := hw1.pos
            have hb61 : (byteAt s (i' + 1) == 61) = true := by
              rw [hp3.byte_beq 61 (by decide)]; rfl
            have hlt : i' + 1 < i' + bl (c :: '=' :: w) := by
              have := Char.utf8Size_pos '='; simp [utf8Size_one hca]; omega
            have hw2 := hw1.cons
            rw [bl_ascii (by decide), show i' + 1 + 1 = i' + 2 by omega] at hw2
            have hrt' : OPB.readTok s i = .rel (if c.toNat == 62 then 0 else 1) (i' + 2)
                (i' + bl (c :: '=' :: w)) (i' + bl piece) := by
              rw [hrt]; simp only [h62, h60, hge, hlt, decide_true, Bool.true_and, hb61, ite_true]
            have hcls : classify (c :: '=' :: w) =
                .rel (relOf (if c.toNat == 62 then 0 else 1)) ::
                  (if w.isEmpty then [] else [.word w]) := by
              rcases c62 with h | h
              · have : c = '>' := (char_eq_iff _ _).mpr h
                subst this; rw [classify_ge]; rfl
              · have : c = '<' := (char_eq_iff _ _).mpr h
                subst this; rw [classify_le]; rfl
            rw [hcls]
            cases w with
            | nil =>
              exact Reads.rel0 hrt' (by simp [utf8Size_one hca, utf8Size_one (show '='.toNat < 128 by decide)]) ih
            | cons x xs =>
              exact Reads.rel1 hrt' (by simpa [utf8Size_one hca, Nat.add_assoc] using hw2)
                (List.cons_ne_nil _ _) ih
          · have hno : ¬ ((byteAt s (i' + 1) == 61) = true ∧ i' + 1 < i' + bl (c :: q)) := by
              rintro ⟨h1, h2⟩
              cases q with
              | nil => simp [utf8Size_one hca] at h2
              | cons x xs =>
                obtain ⟨r3, hp3⟩ := hw1.pos
                rw [hp3.byte_beq 61 (by decide)] at h1
                simp only [beq_iff_eq] at h1
                exact hq1 ⟨xs, by rw [show x = '=' from (char_eq_iff _ _).mpr h1]⟩
            have hrt' : OPB.readTok s i = .word i' (i' + bl (c :: q)) (i' + bl piece) := by
              rw [hrt]
              have h61' : (c.toNat == 61) = false := by
                rcases c62 with h | h <;> simp [h]
              simp only [h62, h60, hge, h61, h61', Bool.true_and, Bool.false_eq_true, ite_false]
              rw [ite_eq_right (by
                intro h'; simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
                exact hno ⟨h'.2, h'.1⟩)]
            have hcls : classify (c :: q) = [.word (c :: q)] := by
              apply classify_word
              · rintro ⟨-, h2⟩
                cases q with
                | nil => simp at h2
                | cons x xs => simp at h2; exact hq1 ⟨xs, by rw [h2]⟩
              · rintro ⟨-, h2⟩
                cases q with
                | nil => simp at h2
                | cons x xs => simp at h2; exact hq1 ⟨xs, by rw [h2]⟩
              · intro h'; rw [h'] at c62; simp at c62
            rw [hcls]
            exact Reads.word hrt' hw' (List.cons_ne_nil _ _) ih
        · have hge : (c.toNat == 62 || c.toNat == 60) = false := by
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; omega
          by_cases c61 : c.toNat = 61
          · have hc : c = '=' := (char_eq_iff _ _).mpr c61
            subst hc
            have hrt' : OPB.readTok s i = .rel 2 (i' + 1) (i' + bl ('=' :: q)) (i' + bl piece) := by
              rw [hrt]; simp only [h62, h60, h61, c61]; rfl
            have hw1 := hw'.cons
            rw [bl_ascii (by decide)] at hw1
            rw [classify_eq]
            cases q with
            | nil => exact Reads.rel0 hrt' (by simp [utf8Size_one (show '='.toNat < 128 by decide)]) ih
            | cons x xs =>
              exact Reads.rel1 hrt' (by simpa [Nat.add_assoc] using hw1) (List.cons_ne_nil _ _) ih
          · have hrt' : OPB.readTok s i = .word i' (i' + bl (c :: q)) (i' + bl piece) := by
              rw [hrt]
              simp only [h62, h60, hge, h61, show (c.toNat == 61) = false by simp [c61],
                Bool.false_and, Bool.false_eq_true, ite_false]
            have hcls : classify (c :: q) = [.word (c :: q)] := by
              apply classify_word
              · rintro ⟨h1, -⟩; rw [h1] at c62; simp at c62
              · rintro ⟨h1, -⟩; rw [h1] at c62; simp at c62
              · intro h'; rw [h'] at c61; simp at c61
            rw [hcls]
            exact Reads.word hrt' hw' (List.cons_ne_nil _ _) ih
termination_by n => n

/-- The position after a token. -/
def nextOf : OPB.Tok → Option Nat
  | .eol _ => none
  | .semi j => some j
  | .word _ _ j => some j
  | .rel _ _ _ j => some j

theorem readTokAt_next (s : String) (i : Nat) :
    ∀ j, nextOf (readTokAt s i) = some j → i < j ∧ j ≤ s.utf8ByteSize := by
  intro j hj
  have hpe : ∀ x, x ≤ s.utf8ByteSize →
      x ≤ OPB.pieceEnd s x ∧ OPB.pieceEnd s x ≤ s.utf8ByteSize := by
    intro x hx
    rw [pieceEnd_eq]
    have := (List.takeWhile_prefix (fun b => !sepB b) (l := (bytes s.toList).drop x)).length_le
    rw [List.length_drop, ← utf8ByteSize_eq] at this
    omega
  unfold readTokAt at hj
  split at hj
  · rename_i hlt
    have := hpe (i + 1) (by omega)
    simp only at hj
    repeat' (split at hj)
    all_goals (simp only [nextOf, Option.some.injEq, reduceCtorEq] at hj; try omega)
  · simp [nextOf] at hj

/-- `readTok` moves forward and stays inside the text. -/
theorem readTok_next {s : String} {i : Nat} {t : OPB.Tok} (h : OPB.readTok s i = t) {j : Nat}
    (hj : nextOf t = some j) : i < j ∧ j ≤ s.utf8ByteSize := by
  rw [readTok_eq] at h
  have := readTokAt_next s _ j (by rw [h]; exact hj)
  have : i ≤ OPB.skipWs s i := by rw [skipWs_eq]; omega
  omega

/-- Agreement of a parser result with a specification result: both fail, or
both succeed with related values. -/
def Agree {α β : Type} (r : Except String α) (o : Option β) (R : α → β → Prop) : Prop :=
  match r, o with
  | .ok a, some b => R a b
  | .error _, none => True
  | _, _ => False

theorem endStmt_reads {s : String} {i p : Nat} {ts : List Token} (h : Reads s i ts p) :
    Agree (OPB.endStmt s i) (if ts = [.semi] then some () else none) (fun p' _ => p' = p) := by
  cases h with
  | eol h1 => simp [OPB.endStmt, h1, Agree]
  | semi h1 h2 =>
    rename_i j ts
    cases h2 with
    | eol h3 => simp [OPB.endStmt, h1, h3, Agree]
    | semi h3 _ => simp [OPB.endStmt, h1, h3, Agree]
    | word h3 _ _ _ => simp [OPB.endStmt, h1, h3, Agree]
    | rel0 h3 _ _ => simp [OPB.endStmt, h1, h3, Agree]
    | rel1 h3 _ _ _ => simp [OPB.endStmt, h1, h3, Agree]
  | word h1 _ _ _ => simp [OPB.endStmt, h1, Agree]
  | rel0 h1 _ _ => simp [OPB.endStmt, h1, Agree]
  | rel1 h1 _ _ _ => simp [OPB.endStmt, h1, Agree]

/-! ## §D Statements -/

/-- The term cache holds only correct entries. -/
def CacheOK (tc : Array Sat.PB.Term) : Prop :=
  ∀ k (hk : k < tc.size), tc[k].1 = 1 →
    tc[k] = (1, if k % 2 = 0 then .pos (k / 2) else .neg (k / 2))

theorem mkTerm_idx {tc : Array Sat.PB.Term} (h : CacheOK tc) (c k : Nat) (l : Sat.PB.Literal)
    (hl : l = if k % 2 = 0 then .pos (k / 2) else .neg (k / 2)) :
    (let t := tc.getD k OPB.noTerm
     if t.1 == 1 then (if c == 1 then t else (c, t.2)) else (c, l)) = (c, l) := by
  simp only [Array.getD_eq_getD_getElem?]
  by_cases hk : k < tc.size
  · rw [Array.getElem?_eq_getElem hk, Option.getD_some]
    by_cases h1 : tc[k].1 = 1
    · rw [h k hk h1, ← hl]
      by_cases hc : c = 1
      · subst hc; simp
      · simp [hc]
    · simp [h1]
  · rw [Array.getElem?_eq_none (by omega), Option.getD_none]
    simp [OPB.noTerm]

theorem mkTerm_eq {tc : Array Sat.PB.Term} (h : CacheOK tc) (c v : Nat) (negLit : Bool) :
    OPB.mkTerm tc c v negLit = (c, if negLit then .neg v else .pos v) := by
  unfold OPB.mkTerm
  cases negLit with
  | false =>
    simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
    exact mkTerm_idx h c (2 * v) _ (by simp [show 2 * v % 2 = 0 by omega])
  | true =>
    simp only [ite_true]
    exact mkTerm_idx h c (2 * v + 1) _
      (by simp [show (2 * v + 1) % 2 = 1 by omega, show (2 * v + 1) / 2 = v by omega])

theorem cacheOK_fill {tc : Array Sat.PB.Term} (h : CacheOK tc) (v cap : Nat) :
    CacheOK (OPB.fillCache tc v cap) := by
  unfold OPB.fillCache
  split
  · have hmid : CacheOK (if 2 * v + 1 < tc.size then tc else tc ++ Array.replicate
        (max (2 * v + 2) (min cap (2 * tc.size)) - tc.size) OPB.noTerm) := by
      split
      · exact h
      · intro k hk h1
        by_cases hk4 : k < tc.size
        · rw [Array.getElem_append_left hk4] at h1 ⊢; exact h k hk4 h1
        · rw [Array.getElem_append_right (by omega)] at h1; simp [OPB.noTerm] at h1
    generalize (if 2 * v + 1 < tc.size then tc else tc ++ Array.replicate
        (max (2 * v + 2) (min cap (2 * tc.size)) - tc.size) OPB.noTerm) = tc' at hmid ⊢
    intro k hk h1
    simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds] at hk h1 ⊢
    rw [Array.getElem_setIfInBounds (by simpa using hk)] at h1 ⊢
    by_cases hk2 : 2 * v + 1 = k
    · subst hk2
      simp [show (2 * v + 1) % 2 = 1 by omega, show (2 * v + 1) / 2 = v by omega]
    · rw [ite_eq_right hk2] at h1 ⊢
      rw [Array.getElem_setIfInBounds (by simpa using hk)] at h1 ⊢
      by_cases hk3 : 2 * v = k
      · subst hk3
        simp [show 2 * v % 2 = 0 by omega]
      · rw [ite_eq_right hk3] at h1 ⊢
        exact hmid k _ h1
  · exact h

theorem geTerm_eq {tc : Array Sat.PB.Term} (h : CacheOK tc) (cap : Nat) (neg : Bool) (c : Nat)
    (negLit : Bool) (v : Nat) :
    (OPB.geTerm tc cap neg c negLit v).1 =
      (c, if negLit != (neg && c != 0) then .neg v else .pos v) ∧
    CacheOK (OPB.geTerm tc cap neg c negLit v).2 := by
  unfold OPB.geTerm
  have hc : CacheOK (if (tc.getD (2 * v) OPB.noTerm).1 == 1 then tc else OPB.fillCache tc v cap) := by
    split
    · exact h
    · exact cacheOK_fill h v cap
  exact ⟨mkTerm_eq hc _ _ _, hc⟩

/-- `≥`-form term to `≤`-form term. -/
def flipT (t : Sat.PB.Term) : Sat.PB.Term := if t.1 = 0 then t else (t.1, t.2.negate)

theorem revFlip_eq {tc : Array Sat.PB.Term} (h : CacheOK tc) :
    ∀ (l out : List Sat.PB.Term), OPB.revFlip tc l out = (l.map flipT).reverse ++ out
  | [], out => rfl
  | (c, lit) :: l, out => by
    rw [OPB.revFlip, revFlip_eq h l]
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    congr 2
    unfold flipT
    by_cases hc : c = 0
    · simp [hc]
    · simp only [hc, beq_iff_eq, ite_false]
      cases lit <;> simp [mkTerm_eq h, Sat.PB.Literal.negate]

/-- The index map of a parser run with base `base` after the names `seen`. -/
def idxB (base : Nat) (seen : List String) (x : String) : Nat :=
  match xIndex? x with
  | some i => i
  | none => base + seen.idxOf x

/-- The name table of the parser state lists `seen`, numbered from `base`. -/
def NamesOK (base : Nat) (names : Std.HashMap String Nat) (order : Array (String × Nat))
    (seen : List String) : Prop :=
  order.toList = seen.mapIdx (fun k x => (x, base + k)) ∧
  (∀ x, names[x]? = if x ∈ seen then some (base + seen.idxOf x) else none) ∧
  (∀ x ∈ seen, xIndex? x = none)

theorem namesOK_empty (base : Nat) : NamesOK base {} #[] [] := by
  refine ⟨rfl, fun x => ?_, fun x hx => by simp at hx⟩
  simp only [List.not_mem_nil, ite_false]
  exact Std.HashMap.getElem?_empty

theorem nsum_eq (neg : Bool) (cN nsum : Nat) :
    (if (neg && cN != 0) = true then nsum + cN else nsum) =
      (if (if neg then -(cN : Int) else (cN : Int)) < 0 then
        nsum + (if neg then -(cN : Int) else (cN : Int)).natAbs else nsum) := by
  cases neg <;> by_cases h : cN = 0 <;> simp [h] <;> omega

theorem psum_eq (neg : Bool) (cN psum : Nat) :
    (if (neg && cN != 0) = true then psum else psum + cN) =
      (if (if neg then -(cN : Int) else (cN : Int)) < 0 then psum else
        psum + (if neg then -(cN : Int) else (cN : Int)).natAbs) := by
  cases neg <;> by_cases h : cN = 0 <;> simp [h] <;> omega

/-- The term of a signed coefficient as the parser builds it. -/
theorem geTerm_norm (neg n : Bool) (c v : Nat) :
    ((c, if n != (neg && c != 0) then Sat.PB.Literal.neg v else .pos v) : Sat.PB.Term) =
      normTerm (if neg then -(c : Int) else c) (if n then .neg v else .pos v) := by
  unfold normTerm
  cases neg <;> cases n <;> by_cases hc : c = 0 <;> simp [hc, Sat.PB.Literal.negate] <;> omega

/-- The parser's step over one term `INT LIT`: the recursive call with the
new term, sums, name table, `x<N>` bound and cache. -/
theorem terms_step {s : String} {base cap : Nat} {obj : Option Bool} {i a e j a2 e2 j2 : Nat}
    {w l : List Char} {acc : List Sat.PB.Term} {nsum psum : Nat} {cs : Array Sat.PB.Constr}
    {objective : Option OPBObjective} {names : Std.HashMap String Nat}
    {order : Array (String × Nat)} {maxX : Nat} {tc : Array Sat.PB.Term} {seen : List String}
    (h1 : OPB.readTok s i = .word a e j) (hw : WordAt s a e w)
    (h2 : OPB.readTok s j = .word a2 e2 j2) (hl : WordAt s a2 e2 l)
    (hn : NamesOK base names order seen) (hc : CacheOK tc) :
    match intOf? w, litOf? l with
    | some c, some (ng, x) => ∃ names' order' tc', NamesOK base names' order' (nameStep seen x) ∧
        CacheOK tc' ∧
        OPB.terms s base cap obj i acc nsum psum cs objective names order maxX tc =
        OPB.terms s base cap obj j2
          (normTerm c (RawTerm.lit (idxB base (nameStep seen x)) ⟨c, ng, x⟩) :: acc)
          (if c < 0 then nsum + c.natAbs else nsum) (if c < 0 then psum else psum + c.natAbs)
          cs objective names' order' (xStep maxX x) tc'
    | _, _ => ∃ msg, OPB.terms s base cap obj i acc nsum psum cs objective names order maxX tc =
        .error msg := by
  obtain ⟨hi1, hi2⟩ := hw.int
  obtain ⟨hl1, hl2⟩ := hl.lit
  have hj1 := readTok_next h1 (j := j) rfl
  have hj2 := readTok_next h2 (j := j2) rfl
  rw [OPB.terms.eq_def, h1]
  simp only
  cases hiw : intOf? w with
  | none =>
    rw [hiw] at hi1
    simp only [hi1, Option.isSome_none, Bool.not_false, ite_true]
    exact ⟨_, rfl⟩
  | some cI =>
    rw [hiw] at hi1
    simp only [hi1, Option.isSome_some, Bool.not_true, Bool.false_eq_true, ite_false, h2]
    cases hlo : litOf? l with
    | none =>
      rw [hlo] at hl1
      simp only [hl1, Option.isSome_none, Bool.not_false, ite_true]
      exact ⟨_, rfl⟩
    | some nx =>
      obtain ⟨ng, x⟩ := nx
      rw [hlo] at hl1
      simp only [hl1, Option.isSome_some, Bool.not_true, Bool.false_eq_true, ite_false]
      obtain ⟨hng, vc, hx, hvar, hwv⟩ := hl2 ng x hlo
      have hcI := hi2 cI hiw
      rw [dite_eq_left ⟨by omega, hj2.2⟩]
      generalize hneg : OPB.isNeg s a = neg at hcI
      generalize hcN : OPB.digitsVal s (OPB.digitsStart s a) e 0 = cN at hcI
      generalize hk : (if (byteAt s a2 == 126) = true then a2 + 1 else a2) = k at hwv
      rw [hng] at *
      subst hcI
      have hsums : ((neg && cN != 0) = true) = ((if neg then -(cN : Int) else (cN : Int)) < 0) := by
        cases neg <;> by_cases h0 : cN = 0 <;> simp [h0] <;> omega
      obtain ⟨hxv1, hxv2⟩ := hwv.xvar hvar
      have hvne : vc ≠ [] := by intro h0; subst h0; simp [OPBSpec.isVar] at hvar
      cases hxi : xIndex? x with
      | some xi =>
        rw [hx] at hxi
        rw [hxi] at hxv1
        simp only [hxv1, Option.isSome_some, ite_true]
        have hv := hxv2 xi hxi
        rw [hv]
        obtain ⟨⟨t, tc'⟩, hg⟩ : ∃ q, OPB.geTerm tc cap neg cN ng xi = q := ⟨_, rfl⟩
        obtain ⟨ht, hc'⟩ := geTerm_eq hc cap neg cN ng xi
        rw [hg] at ht hc'
        simp only at ht hc'
        rw [hg]
        rw [← hx] at hxi
        have hns : nameStep seen x = seen := by simp [nameStep, hxi]
        refine ⟨names, order, tc', by rw [hns]; exact hn, hc', ?_⟩
        simp only [hns]
        congr 1
        · rw [ht, geTerm_norm]
          simp [RawTerm.lit, idxB, hxi]
        · exact nsum_eq neg cN nsum
        · exact psum_eq neg cN psum
        · simp [xStep, hxi]
      | none =>
        rw [hx] at hxi
        rw [hxi] at hxv1
        simp only [hxv1, Option.isSome_none, Bool.false_eq_true, ite_false]
        rw [hwv.text hvne, ← hx]
        rw [← hx] at hxi
        have hmx : xStep maxX x = maxX := by simp [xStep, hxi]
        rw [hmx]
        obtain ⟨hn1, hn2, hn3⟩ := hn
        rw [hn2 x]
        by_cases hxs : x ∈ seen
        · simp only [hxs, ite_true]
          obtain ⟨⟨t, tc'⟩, hg⟩ : ∃ q, OPB.geTerm tc cap neg cN ng (base + seen.idxOf x) = q :=
            ⟨_, rfl⟩
          obtain ⟨ht, hc'⟩ := geTerm_eq hc cap neg cN ng (base + seen.idxOf x)
          rw [hg] at ht hc'
          simp only at ht hc'
          rw [hg]
          have hns : nameStep seen x = seen := by simp [nameStep, hxs]
          refine ⟨names, order, tc', by rw [hns]; exact ⟨hn1, hn2, hn3⟩, hc', ?_⟩
          simp only [hns]
          congr 1
          · rw [ht, geTerm_norm]
            simp [RawTerm.lit, idxB, hxi]
          · exact nsum_eq neg cN nsum
          · exact psum_eq neg cN psum
        · simp only [hxs, ite_false]
          have hsz : order.size = seen.length := by
            rw [← Array.length_toList, hn1, List.length_mapIdx]
          rw [hsz]
          obtain ⟨⟨t, tc'⟩, hg⟩ : ∃ q, OPB.geTerm tc cap neg cN ng (base + seen.length) = q :=
            ⟨_, rfl⟩
          obtain ⟨ht, hc'⟩ := geTerm_eq hc cap neg cN ng (base + seen.length)
          rw [hg] at ht hc'
          simp only at ht hc'
          rw [hg]
          have hns : nameStep seen x = seen ++ [x] := by simp [nameStep, hxi, hxs]
          have hidx : (seen ++ [x]).idxOf x = seen.length := by
            rw [List.idxOf_append, ite_eq_right hxs]; simp
          refine ⟨names.insert x (base + seen.length), order.push (x, base + seen.length), tc',
            ?_, hc', ?_⟩
          · rw [hns]
            refine ⟨by simp [hn1], fun y => ?_, fun y hy => ?_⟩
            · rw [Std.HashMap.getElem?_insert]
              by_cases hy : x = y
              · subst hy; simp [hidx]
              · have : (x == y) = false := by simpa using hy
                rw [this, hn2 y]
                simp only [List.mem_append, List.mem_singleton]
                by_cases hys : y ∈ seen
                · have : (seen ++ [x]).idxOf y = seen.idxOf y := by
                    rw [List.idxOf_append, ite_eq_left hys]
                  simp [hys, this]
                · simp [hys, Ne.symm hy]
            · rcases List.mem_append.mp hy with hy | hy
              · exact hn3 y hy
              · rw [List.mem_singleton.mp hy]; exact hxi
          · rw [hns]
            congr 1
            · rw [ht, geTerm_norm]
              simp [RawTerm.lit, idxB, hxi, hidx]
            · exact nsum_eq neg cN nsum
            · exact psum_eq neg cN psum

/-- The accumulated part of a statement in the parser: `≥`-form terms
(reversed), the sums of the negative and positive coefficients, the names seen,
the `x<N>` bound. -/
structure Acc where
  acc : List Sat.PB.Term
  nsum : Nat
  psum : Nat
  seen : List String
  maxX : Nat

/-- The parser's step over one raw term. -/
def stepAcc (base : Nat) (A : Acc) (t : RawTerm) : Acc :=
  { acc := normTerm t.coeff (t.lit (idxB base (nameStep A.seen t.name))) :: A.acc,
    nsum := if t.coeff < 0 then A.nsum + t.coeff.natAbs else A.nsum,
    psum := if t.coeff < 0 then A.psum else A.psum + t.coeff.natAbs,
    seen := nameStep A.seen t.name,
    maxX := xStep A.maxX t.name }

/-- The constraints the parser pushes at the end of a constraint line. -/
def finishConstr (A : Acc) (r : Rel) (d : Int) : List Sat.PB.Constr :=
  let ge : Sat.PB.Constr := ⟨A.acc.reverse, (d + A.nsum).toNat⟩
  let le : Sat.PB.Constr := ⟨A.acc.reverse.map flipT, (A.psum - d).toNat⟩
  match r with
  | .ge => [ge]
  | .le => [le]
  | .eq => [ge, le]

/-- The objective the parser stores at the end of an objective line. -/
def finishObj (A : Acc) (isMax : Bool) (k : Int) : OPBObjective :=
  if isMax then { terms := A.acc.reverse.map flipT, offset := -k - A.psum, fromMax := true }
  else { terms := A.acc.reverse, offset := k - A.nsum, fromMax := false }

theorem relOf_eq (k : Nat) : relOf k = if k == 0 then .ge else if k == 1 then .le else .eq := rfl

theorem constrBody_word_word (w l : List Char) (ts : List Token) :
    constrBody (.word w :: .word l :: ts) =
      match intOf? w, litOf? l with
      | some c, some (n, x) => (constrBody ts).map fun (rts, r, d) => (⟨c, n, x⟩ :: rts, r, d)
      | _, _ => none := by
  simp only [constrBody]
  cases intOf? w <;> cases litOf? l <;> simp
  cases constrBody ts <;> simp

theorem objBody_word_word (w l : List Char) (ts : List Token) :
    objBody (.word w :: .word l :: ts) =
      match intOf? w, litOf? l with
      | some c, some (n, x) => (objBody ts).map fun (rts, k) => (⟨c, n, x⟩ :: rts, k)
      | _, _ => none := by
  simp only [objBody]
  cases intOf? w <;> cases litOf? l <;> simp
  cases objBody ts <;> simp

theorem intVal_eq {s : String} {a e : Nat} :
    OPB.intVal s a e = if OPB.isNeg s a then -(OPB.digitsVal s (OPB.digitsStart s a) e 0 : Int)
      else (OPB.digitsVal s (OPB.digitsStart s a) e 0 : Int) := rfl

/-- **Statement body, constraint**: the parser's `terms` against `constrBody`. -/
theorem terms_constr (s : String) (base cap : Nat) : ∀ (n : Nat) (ts : List Token),
    ts.length = n → ∀ {i p : Nat}, Reads s i ts p →
    ∀ (acc : List Sat.PB.Term) (nsum psum : Nat) (cs : Array Sat.PB.Constr)
      (objective : Option OPBObjective) (names : Std.HashMap String Nat)
      (order : Array (String × Nat)) (maxX : Nat) (tc : Array Sat.PB.Term) (seen : List String),
    NamesOK base names order seen → CacheOK tc →
    Agree (OPB.terms s base cap none i acc nsum psum cs objective names order maxX tc)
      (constrBody ts) (fun r b => r.1 = p ∧
        let A := b.1.foldl (stepAcc base) ⟨acc, nsum, psum, seen, maxX⟩
        NamesOK base r.2.names r.2.order A.seen ∧ CacheOK r.2.tc ∧ r.2.maxX = A.maxX ∧
        r.2.objective = objective ∧ r.2.constrs.toList = cs.toList ++ finishConstr A b.2.1 b.2.2)
  | n, ts, hn, i, p, hR, acc, nsum, psum, cs, objective, names, order, maxX, tc, seen, hN, hC => by
    cases hR with
    | eol h1 =>
      rw [OPB.terms.eq_def, h1]; simp [Agree, constrBody]
    | semi h1 _ =>
      rw [OPB.terms.eq_def, h1]; simp [Agree, constrBody]
    | rel1 h1 hw hne hR2 =>
      rename_i k ra e j w ts'
      have hlt : ra < e := by
        obtain ⟨_, _, he⟩ := hw; obtain ⟨c, cs', rfl⟩ := List.exists_cons_of_ne_nil hne
        have := @bl_pos c cs'; omega
      obtain ⟨hi1, hi2⟩ := hw.int
      have hE := endStmt_reads hR2
      rw [OPB.terms.eq_def, h1]
      simp only [hlt, ite_true]
      by_cases hts : ts' = [.semi]
      · subst hts
        cases hiw : intOf? w with
        | none =>
          rw [hiw] at hi1
          simp [hi1, Agree, constrBody, hiw]
        | some d =>
          rw [hiw] at hi1
          simp only [ite_true] at hE
          revert hE
          cases hes : OPB.endStmt s j with
          | error msg => simp [Agree]
          | ok p' =>
            intro hE
            simp only [Agree] at hE
            subst hE
            simp only [hi1, Option.isSome_some, Bool.not_true, Bool.false_eq_true, ite_false,
              constrBody, hiw, Option.map_some, Agree, List.foldl_nil, true_and]
            refine ⟨hN, hC, ?_⟩
            have hd := hi2 d hiw
            rw [← intVal_eq] at hd
            subst hd
            simp only [finishConstr, relOf_eq, revFlip_eq hC, List.map_reverse]
            split <;> (try split) <;> simp_all
      · have hcb : constrBody (.rel (relOf k) :: .word w :: ts') = none := by
          unfold constrBody; split <;> simp_all
        rw [hcb]
        simp only [hts, ite_false] at hE
        revert hE
        cases hes : OPB.endStmt s j with
        | ok p' => simp [Agree]
        | error msg =>
          intro _
          by_cases hi : OPB.isInt s ra e
          · simp [hi, Agree]
          · simp [hi, Agree]
    | rel0 h1 hra hR2 =>
      rename_i k ra e j ts'
      rw [OPB.terms.eq_def, h1]
      simp only [hra, Nat.lt_irrefl, ite_false]
      cases hR2 with
      | word h2 hw hne hR3 =>
        rename_i a e2 j2 w ts''
        obtain ⟨hi1, hi2⟩ := hw.int
        have hE := endStmt_reads hR3
        simp only [h2]
        by_cases hts : ts'' = [.semi]
        · subst hts
          cases hiw : intOf? w with
          | none =>
            rw [hiw] at hi1
            simp [hi1, Agree, constrBody, hiw]
          | some d =>
            rw [hiw] at hi1
            simp only [ite_true] at hE
            revert hE
            cases hes : OPB.endStmt s j2 with
            | error msg => simp [Agree]
            | ok p' =>
              intro hE
              simp only [Agree] at hE
              subst hE
              simp only [hi1, Option.isSome_some, Bool.not_true, Bool.false_eq_true, ite_false,
                constrBody, hiw, Option.map_some, Agree, List.foldl_nil, true_and]
              refine ⟨hN, hC, ?_⟩
              have hd := hi2 d hiw
              rw [← intVal_eq] at hd
              subst hd
              simp only [finishConstr, relOf_eq, revFlip_eq hC, List.map_reverse]
              split <;> (try split) <;> simp_all
        · have hcb : constrBody (.rel (relOf k) :: .word w :: ts'') = none := by
            unfold constrBody; split <;> simp_all
          rw [hcb]
          simp only [hts, ite_false] at hE
          revert hE
          cases hes : OPB.endStmt s j2 with
          | ok p' => simp [Agree]
          | error msg =>
            intro _
            by_cases hi : OPB.isInt s a e2
            · simp [hi, Agree]
            · simp [hi, Agree]
      | eol h2 => simp [h2, Agree, constrBody]
      | semi h2 _ => simp [h2, Agree, constrBody]
      | rel0 h2 _ _ => simp [h2, Agree, constrBody]
      | rel1 h2 _ _ _ => simp [h2, Agree, constrBody]
    | word h1 hw hne hR2 =>
      rename_i a e j w ts'
      cases hR2 with
      | word h2 hl hne2 hR3 =>
        rename_i a2 e2 j2 l ts''
        have hstep := terms_step (cap := cap) (obj := none) (acc := acc) (nsum := nsum)
          (psum := psum) (cs := cs) (objective := objective) (maxX := maxX) h1 hw h2 hl hN hC
        rw [constrBody_word_word]
        revert hstep
        cases intOf? w with
        | none => intro ⟨msg, h⟩; rw [h]; simp [Agree]
        | some c =>
          cases hlo : litOf? l with
          | none => intro ⟨msg, h⟩; rw [h]; simp [Agree]
          | some nx =>
            obtain ⟨ng, x⟩ := nx
            intro ⟨names', order', tc', hN', hC', heq⟩
            simp only
            rw [heq]
            have _hlen : ts''.length < n := by simp at hn; omega
            have ih := terms_constr s base cap ts''.length ts'' rfl hR3
              (normTerm c (RawTerm.lit (idxB base (nameStep seen x)) ⟨c, ng, x⟩) :: acc)
              (if c < 0 then nsum + c.natAbs else nsum) (if c < 0 then psum else psum + c.natAbs)
              cs objective names' order' (xStep maxX x) tc' (nameStep seen x) hN' hC'
            revert ih
            generalize OPB.terms s base cap none j2
              (normTerm c (RawTerm.lit (idxB base (nameStep seen x)) ⟨c, ng, x⟩) :: acc)
              (if c < 0 then nsum + c.natAbs else nsum) (if c < 0 then psum else psum + c.natAbs)
              cs objective names' order' (xStep maxX x) tc' = res
            cases constrBody ts'' with
            | none => cases res <;> simp [Agree]
            | some b =>
              simp only [Option.map_some]
              cases res with
              | error msg => simp [Agree]
              | ok r =>
                simp only [Agree]
                intro h
                simpa [List.foldl_cons, stepAcc] using h
      | eol h2 =>
        rw [OPB.terms.eq_def, h1]
        by_cases hi : OPB.isInt s a e <;> simp [hi, h2, Agree, constrBody]
      | semi h2 _ =>
        rw [OPB.terms.eq_def, h1]
        by_cases hi : OPB.isInt s a e <;> simp [hi, h2, Agree, constrBody]
      | rel0 h2 _ _ =>
        rw [OPB.terms.eq_def, h1]
        by_cases hi : OPB.isInt s a e <;> simp [hi, h2, Agree, constrBody]
      | rel1 h2 _ _ _ =>
        rw [OPB.terms.eq_def, h1]
        by_cases hi : OPB.isInt s a e <;> simp [hi, h2, Agree, constrBody]
termination_by n => n

theorem finishObj_eq {tc : Array Sat.PB.Term} (hC : CacheOK tc) (acc : List Sat.PB.Term)
    (nsum psum : Nat) (seen : List String) (maxX : Nat) (isMax : Bool) (k : Int) :
    (if isMax then ({ terms := OPB.revFlip tc acc [], offset := -k - psum, fromMax := true } :
        OPBObjective)
      else { terms := acc.reverse, offset := k - nsum, fromMax := false }) =
      finishObj ⟨acc, nsum, psum, seen, maxX⟩ isMax k := by
  cases isMax <;> simp [finishObj, revFlip_eq hC, List.map_reverse]

/-- **Statement body, objective**: the parser's `terms` against `objBody`. -/
theorem terms_obj (s : String) (base cap : Nat) (isMax : Bool) : ∀ (n : Nat) (ts : List Token),
    ts.length = n → ∀ {i p : Nat}, Reads s i ts p →
    ∀ (acc : List Sat.PB.Term) (nsum psum : Nat) (cs : Array Sat.PB.Constr)
      (objective : Option OPBObjective) (names : Std.HashMap String Nat)
      (order : Array (String × Nat)) (maxX : Nat) (tc : Array Sat.PB.Term) (seen : List String),
    NamesOK base names order seen → CacheOK tc →
    Agree (OPB.terms s base cap (some isMax) i acc nsum psum cs objective names order maxX tc)
      (objBody ts) (fun r b => r.1 = p ∧
        let A := b.1.foldl (stepAcc base) ⟨acc, nsum, psum, seen, maxX⟩
        NamesOK base r.2.names r.2.order A.seen ∧ CacheOK r.2.tc ∧ r.2.maxX = A.maxX ∧
        r.2.constrs = cs ∧ r.2.objective = some (finishObj A isMax b.2))
  | n, ts, hn, i, p, hR, acc, nsum, psum, cs, objective, names, order, maxX, tc, seen, hN, hC => by
    cases hR with
    | eol h1 =>
      rw [OPB.terms.eq_def, h1]; simp [Agree, objBody]
    | rel0 h1 _ _ =>
      rw [OPB.terms.eq_def, h1]; simp [Agree, objBody]
    | rel1 h1 _ _ _ =>
      rw [OPB.terms.eq_def, h1]; simp [Agree, objBody]
    | semi h1 hR2 =>
      rename_i j ts'
      have hE := endStmt_reads (Reads.semi h1 hR2)
      rw [OPB.terms.eq_def, h1]
      simp only
      by_cases hts : ts' = []
      · subst hts
        simp only [ite_true] at hE
        revert hE
        cases hes : OPB.endStmt s i with
        | error msg => simp [Agree]
        | ok p' =>
          intro hE
          simp only [Agree] at hE
          subst hE
          simp only [objBody, Agree, List.foldl_nil, true_and]
          refine ⟨hN, hC, ?_⟩; rw [← finishObj_eq hC]; try simp
      · have hob : objBody (.semi :: ts') = none := by
          unfold objBody; split <;> simp_all
        rw [hob]
        simp only [List.cons.injEq, hts, and_false, ite_false] at hE
        revert hE
        cases hes : OPB.endStmt s i with
        | ok p' => simp [Agree]
        | error msg => simp [Agree]
    | word h1 hw hne hR2 =>
      rename_i a e j w ts'
      cases hR2 with
      | word h2 hl hne2 hR3 =>
        rename_i a2 e2 j2 l ts''
        have hstep := terms_step (cap := cap) (obj := some isMax) (acc := acc) (nsum := nsum)
          (psum := psum) (cs := cs) (objective := objective) (maxX := maxX) h1 hw h2 hl hN hC
        rw [objBody_word_word]
        revert hstep
        cases intOf? w with
        | none => intro ⟨msg, h⟩; rw [h]; simp [Agree]
        | some c =>
          cases hlo : litOf? l with
          | none => intro ⟨msg, h⟩; rw [h]; simp [Agree]
          | some nx =>
            obtain ⟨ng, x⟩ := nx
            intro ⟨names', order', tc', hN', hC', heq⟩
            simp only
            rw [heq]
            have _hlen : ts''.length < n := by simp at hn; omega
            have ih := terms_obj s base cap isMax ts''.length ts'' rfl hR3
              (normTerm c (RawTerm.lit (idxB base (nameStep seen x)) ⟨c, ng, x⟩) :: acc)
              (if c < 0 then nsum + c.natAbs else nsum) (if c < 0 then psum else psum + c.natAbs)
              cs objective names' order' (xStep maxX x) tc' (nameStep seen x) hN' hC'
            revert ih
            generalize OPB.terms s base cap (some isMax) j2
              (normTerm c (RawTerm.lit (idxB base (nameStep seen x)) ⟨c, ng, x⟩) :: acc)
              (if c < 0 then nsum + c.natAbs else nsum) (if c < 0 then psum else psum + c.natAbs)
              cs objective names' order' (xStep maxX x) tc' = res
            cases objBody ts'' with
            | none => cases res <;> simp [Agree]
            | some b =>
              simp only [Option.map_some]
              cases res with
              | error msg => simp [Agree]
              | ok r =>
                simp only [Agree]
                intro h
                simpa [List.foldl_cons, stepAcc] using h
      | semi h2 hR3 =>
        rename_i j2 ts''
        obtain ⟨hi1, hi2⟩ := hw.int
        have hE := endStmt_reads (Reads.semi h2 hR3)
        rw [OPB.terms.eq_def, h1]
        simp only
        cases hiw : intOf? w with
        | none =>
          rw [hiw] at hi1
          cases ts'' <;> simp [hi1, Agree, objBody, hiw]
        | some k =>
          rw [hiw] at hi1
          simp only [hi1, Option.isSome_some, Bool.not_true, Bool.false_eq_true, ite_false, h2]
          by_cases hts : ts'' = []
          · subst hts
            simp only [ite_true] at hE
            revert hE
            cases hes : OPB.endStmt s j with
            | error msg => simp [Agree]
            | ok p' =>
              intro hE
              simp only [Agree] at hE
              subst hE
              simp only [objBody, hiw, Option.map_some, Agree, List.foldl_nil, true_and]
              have hk := hi2 k hiw
              rw [← intVal_eq] at hk
              subst hk
              refine ⟨hN, hC, ?_⟩; rw [← finishObj_eq hC]; try simp
          · have hob : objBody (.word w :: .semi :: ts'') = none := by
              unfold objBody; split <;> simp_all
            rw [hob]
            simp only [List.cons.injEq, hts, and_false, ite_false] at hE
            revert hE
            cases hes : OPB.endStmt s j with
            | ok p' => simp [Agree]
            | error msg => simp [Agree]
      | eol h2 =>
        rw [OPB.terms.eq_def, h1]
        by_cases hi : OPB.isInt s a e <;> simp [hi, h2, Agree, objBody]
      | rel0 h2 _ _ =>
        rw [OPB.terms.eq_def, h1]
        by_cases hi : OPB.isInt s a e <;> simp [hi, h2, Agree, objBody]
      | rel1 h2 _ _ _ =>
        rw [OPB.terms.eq_def, h1]
        by_cases hi : OPB.isInt s a e <;> simp [hi, h2, Agree, objBody]
termination_by n => n

/-- The parser state between statements, as lists. -/
structure RState where
  constrs : List Sat.PB.Constr
  objective : Option OPBObjective
  seen : List String
  maxX : Nat

/-- The parser's step over one raw statement. -/
def stmtStep (base : Nat) (S : RState) : Stmt → RState
  | .constraint ⟨ts, r, d⟩ =>
    let A := ts.foldl (stepAcc base) ⟨[], 0, 0, S.seen, S.maxX⟩
    ⟨S.constrs ++ finishConstr A r d, S.objective, A.seen, A.maxX⟩
  | .objective ⟨m, ts, k⟩ =>
    let A := ts.foldl (stepAcc base) ⟨[], 0, 0, S.seen, S.maxX⟩
    ⟨S.constrs, some (finishObj A m k), A.seen, A.maxX⟩

/-- The parser's step with its placement check: an objective is read only
in the initial state (no constraint and no objective yet). -/
def stmtStepChk (base : Nat) (S : RState) : Stmt → Option RState
  | .objective o =>
    if S.constrs.isEmpty && S.objective.isNone then some (stmtStep base S (.objective o))
    else none
  | .constraint c => some (stmtStep base S (.constraint c))

/-- The parser state `st` is described by `S`. -/
def StRel (base : Nat) (st : OPB.St) (S : RState) : Prop :=
  NamesOK base st.names st.order S.seen ∧ CacheOK st.tc ∧ st.maxX = S.maxX ∧
    st.constrs.toList = S.constrs ∧ st.objective = S.objective

theorem agree_map {α β γ : Type} (r : Except String α) (o : Option β) (f : β → γ)
    (R : α → γ → Prop) : Agree r (o.map f) R ↔ Agree r o (fun a b => R a (f b)) := by
  cases r <;> cases o <;> simp [Agree]

theorem agree_mono {α β : Type} {r : Except String α} {o : Option β} {R R' : α → β → Prop}
    (h : Agree r o R) (hR : ∀ a b, R a b → R' a b) : Agree r o R' := by
  revert h; cases r <;> cases o <;> simp [Agree]; exact hR _ _

/-- A constraint statement passes the placement check. -/
theorem agree_bind_constraint {α : Type} (base : Nat) (S : RState) (r : Except String α)
    (x : Option (List RawTerm × Rel × Int)) (R : α → RState → Prop) :
    Agree r ((x.map fun (t, r', d) => Stmt.constraint ⟨t, r', d⟩).bind (stmtStepChk base S)) R ↔
      Agree r x (fun a b => R a (stmtStep base S (.constraint ⟨b.1, b.2.1, b.2.2⟩))) := by
  cases r <;> cases x <;> simp [Agree, stmtStepChk]

theorem readStmt_other (ts : List Token) (h : ∀ w ts', ts ≠ .word w :: ts') :
    readStmt ts = (constrBody ts).map fun (t, r, d) => .constraint ⟨t, r, d⟩ := by
  unfold readStmt; split
  · rename_i w ts'; exact absurd rfl (h w ts')
  · rfl

/-- **One statement line**: the parser's `stmt` against `readStmt` and the
placement check. -/
theorem stmt_agree {s : String} {base cap i p : Nat} {ts : List Token} (hR : Reads s i ts p)
    {st : OPB.St} {S : RState} (hS : StRel base st S) :
    Agree (OPB.stmt s base cap i st) ((readStmt ts).bind (stmtStepChk base S))
      (fun r S' => r.1 = p ∧ StRel base r.2 S') := by
  obtain ⟨hN, hC, hM, hCs, hO⟩ := hS
  obtain ⟨constrs, objective, names, order, maxX, tc⟩ := st
  simp only at hN hC hM hCs hO
  subst hM hO
  have hcon : ∀ {i'}, Reads s i' ts p → (∀ w ts', ts ≠ .word w :: ts') →
      Agree (OPB.terms s base cap none i' [] 0 0 constrs S.objective names order S.maxX tc)
        ((readStmt ts).bind (stmtStepChk base S)) (fun r S' => r.1 = p ∧ StRel base r.2 S') := by
    intro i' hR' hne
    rw [readStmt_other ts hne, agree_bind_constraint]
    refine agree_mono (terms_constr s base cap _ ts rfl hR' [] 0 0 constrs S.objective names
      order S.maxX tc S.seen hN hC) ?_
    rintro ⟨p', st'⟩ ⟨rts, r, d⟩ ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, h2, h3, h4, by rw [h6, hCs]; rfl, h5⟩
  cases hR with
  | eol h1 =>
    simp only [OPB.stmt, h1]; exact hcon (Reads.eol h1) (by simp)
  | semi h1 h2 =>
    simp only [OPB.stmt, h1]; exact hcon (Reads.semi h1 h2) (by simp)
  | rel0 h1 h2 h3 =>
    simp only [OPB.stmt, h1]; exact hcon (Reads.rel0 h1 h2 h3) (by simp)
  | rel1 h1 h2 h3 h4 =>
    simp only [OPB.stmt, h1]; exact hcon (Reads.rel1 h1 h2 h3 h4) (by simp)
  | word h1 hw hne hR2 =>
    rename_i a e j w ts'
    simp only [OPB.stmt, h1]
    rw [hw.minMax]
    have hempty : constrs.isEmpty = S.constrs.isEmpty := by
      rw [← Array.isEmpty_toList, hCs]
    have hobj : ∀ m, Agree
        (if (constrs.isEmpty && S.objective.isNone) = true then
          OPB.terms s base cap (some m) j [] 0 0 constrs S.objective names order S.maxX tc
         else .error "an objective must be the first statement and occur only once")
        (((objBody ts').map fun (t, k) => Stmt.objective ⟨m, t, k⟩).bind (stmtStepChk base S))
        (fun r S' => r.1 = p ∧ StRel base r.2 S') := by
      intro m
      rw [hempty]
      by_cases hc : (S.constrs.isEmpty && S.objective.isNone) = true
      · rw [ite_eq_left hc]
        have hb : ((objBody ts').map fun (t, k) => Stmt.objective ⟨m, t, k⟩).bind
            (stmtStepChk base S) =
            (objBody ts').map fun (t, k) => stmtStep base S (.objective ⟨m, t, k⟩) := by
          cases objBody ts' <;> simp [stmtStepChk, hc]
        rw [hb, agree_map]
        refine agree_mono (terms_obj s base cap m _ ts' rfl hR2 [] 0 0 constrs S.objective names
          order S.maxX tc S.seen hN hC) ?_
        rintro ⟨p', st'⟩ ⟨rts, k⟩ ⟨h1, h2, h3, h4, h5, h6⟩
        exact ⟨h1, h2, h3, h4, by rw [h5, hCs]; rfl, h6⟩
      · rw [ite_eq_right hc]
        cases objBody ts' <;> simp [Agree, stmtStepChk, hc]
    by_cases hmin : w = ['m', 'i', 'n', ':']
    · simp only [hmin, ite_true, readStmt]; exact hobj false
    · by_cases hmax : w = ['m', 'a', 'x', ':']
      · simp only [hmax, ite_true, readStmt]; exact hobj true
      · simp only [hmin, hmax, ite_false, readStmt]
        obtain ⟨c, w', rfl⟩ := List.exists_cons_of_ne_nil hne
        obtain ⟨r, hp⟩ := hw.pos
        have hat : (byteAt s a == 64) = (c.toNat == 64) := hp.byte_beq 64 (by decide)
        rw [hat]
        by_cases hc : c = '@'
        · subst hc
          simp only [show ('@'.toNat == 64) = true from rfl, ite_true, List.head?_cons]
          rw [hw.label]
          cases hlab : isLabel ('@' :: w')
          · simp [Agree]
          · simp only [ite_true]
            rw [agree_bind_constraint]
            refine agree_mono (terms_constr s base cap _ ts' rfl hR2 [] 0 0 constrs S.objective
              names order S.maxX tc S.seen hN hC) ?_
            rintro ⟨p', st'⟩ ⟨rts, r, d⟩ ⟨h1, h2, h3, h4, h5, h6⟩
            exact ⟨h1, h2, h3, h4, by rw [h6, hCs]; rfl, h5⟩
        · have h64 : (c.toNat == 64) = false := by
            simp only [beq_eq_false_iff_ne]; intro h'; exact hc ((char_eq_iff _ _).mpr h')
          simp only [h64, Bool.false_eq_true, ite_false, List.head?_cons, Option.some.injEq, hc]
          rw [agree_bind_constraint]
          refine agree_mono (terms_constr s base cap _ _ rfl (Reads.word h1 hw hne hR2) [] 0 0
            constrs S.objective names order S.maxX tc S.seen hN hC) ?_
          rintro ⟨p', st'⟩ ⟨rts, r, d⟩ ⟨h1, h2, h3, h4, h5, h6⟩
          exact ⟨h1, h2, h3, h4, by rw [h6, hCs]; rfl, h5⟩

/-! ## §E Lines and the file -/

theorem dropWhile_nil_all {α} {p : α → Bool} : ∀ {l : List α}, l.dropWhile p = [] → ∀ x ∈ l, p x
  | [], _, x, hx => by simp at hx
  | a :: l, h, x, hx => by
    rw [List.dropWhile_cons] at h
    split at h
    · rename_i ha
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha
      · exact dropWhile_nil_all h x hx
    · simp at h

theorem takeWhile_of_all {α} {q : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, q x) → l.takeWhile q = l
  | [], _ => rfl
  | a :: l, h => by
    rw [List.takeWhile_cons, ite_eq_left (h a List.mem_cons_self),
      takeWhile_of_all fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem dropWhile_of_all {α} {q : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, q x) → l.dropWhile q = []
  | [], _ => rfl
  | a :: l, h => by
    rw [List.dropWhile_cons, ite_eq_left (h a List.mem_cons_self),
      dropWhile_of_all fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem dropWhile_idem {α} (p : α → Bool) (l : List α) :
    (l.dropWhile p).dropWhile p = l.dropWhile p := by
  cases h : l.dropWhile p with
  | nil => rfl
  | cons c r =>
    have := List.head_dropWhile_not p (l := l) (by rw [h]; simp)
    simp only [h, List.head_cons] at this
    rw [List.dropWhile_cons, ite_eq_right (by simp [this])]

/-- `Reads` from another position with the same first token. -/
theorem Reads.move {s : String} {i i' p : Nat} {ts : List Token} (h : Reads s i ts p)
    (he : OPB.readTok s i' = OPB.readTok s i) : Reads s i' ts p := by
  cases h with
  | eol h1 => exact Reads.eol (he.trans h1)
  | semi h1 h2 => exact Reads.semi (he.trans h1) h2
  | word h1 h2 h3 h4 => exact Reads.word (he.trans h1) h2 h3 h4
  | rel0 h1 h2 h3 => exact Reads.rel0 (he.trans h1) h2 h3
  | rel1 h1 h2 h3 h4 => exact Reads.rel1 (he.trans h1) h2 h3 h4

theorem mem_takeWhile_imp' {α} {q : α → Bool} : ∀ {l : List α} {x : α}, x ∈ l.takeWhile q → q x
  | [], _, h => by simp at h
  | a :: l, x, h => by
    rw [List.takeWhile_cons] at h
    split at h
    · rename_i ha
      rcases List.mem_cons.mp h with rfl | h
      · exact ha
      · exact mem_takeWhile_imp' h
    · simp at h

/-- The lines after the end of a line: none at the end of the text, the lines
after the LF otherwise. -/
def restLines : List Char → List (List Char)
  | [] => []
  | _ :: r' => splitLines r'

theorem splitLines_eq : ∀ r : List Char, splitLines r =
    r.takeWhile (· != '\n') :: restLines (r.dropWhile (· != '\n'))
  | [] => rfl
  | c :: r => by
    by_cases hc : c = '\n'
    · subst hc; simp [splitLines, restLines]
    · have ih := splitLines_eq r
      have hc' : (c != '\n') = true := by simpa using hc
      simp only [splitLines, show (c == '\n') = false by simpa using hc, Bool.false_eq_true,
        ite_false, List.takeWhile_cons, hc', ite_true, List.dropWhile_cons]
      rw [ih]

theorem lines_ge {s : String} {base cap i line : Nat} {st : OPB.St}
    (h : s.utf8ByteSize ≤ i) : OPB.lines s base cap i line st = .ok st := by
  rw [OPB.lines]; simp [show ¬ i < s.utf8ByteSize by omega]

theorem readLine_blank {l : List Char} (h : l.dropWhile isBlank = []) : readLine l = some none := by
  simp [readLine, h]

/-- **The lines of the text**: the parser's `lines` against `readLines ∘ splitLines`
followed by the parser's steps with the placement check. -/
theorem lines_agree (s : String) (base cap : Nat) : ∀ (n : Nat) (r : List Char), r.length = n →
    ∀ {i line : Nat} {st : OPB.St} {S : RState}, Pos s i r → StRel base st S →
    Agree (OPB.lines s base cap i line st)
      ((readLines (splitLines r)).bind fun sts => sts.foldlM (stmtStepChk base) S) (StRel base)
  | n, r, hn, i, line, st, S, hp, hS => by
    by_cases hlt : i < s.utf8ByteSize
    · rw [OPB.lines, dite_eq_left hlt]
      obtain ⟨hsk, hpsk⟩ := hp.skipWs
      have hl := List.takeWhile_append_dropWhile (p := (· != '\n')) (l := r)
      have hlf : ∀ x, (r.dropWhile (· != '\n')).head? = some x → x = '\n' := by
        intro x hx
        cases hr : r.dropWhile (· != '\n') with
        | nil => simp [hr] at hx
        | cons y ys =>
          have := List.head_dropWhile_not (· != '\n') (l := r) (by rw [hr]; simp)
          simp only [hr, List.head?_cons, Option.some.injEq] at hx; subst hx
          simp only [hr, List.head_cons] at this; simpa using this
      have hstopB : ∀ x, (r.dropWhile (· != '\n')).head? = some x → isBlank x = false :=
        fun x hx => by rw [hlf x hx]; rfl
      have hlfl : '\n' ∉ r.takeWhile (· != '\n') := fun h' => by
        have := mem_takeWhile_imp' h'; simp at this
      rw [splitLines_eq r]
      -- the line and the rest of the text
      generalize hL : r.takeWhile (· != '\n') = l at hl hlfl
      generalize hRst : r.dropWhile (· != '\n') = rest at hl hlf hstopB
      subst hl
      have hdw : (l ++ rest).dropWhile isBlank = l.dropWhile isBlank ++ rest :=
        dropWhile_append_stop hstopB l
      have htw : (l ++ rest).takeWhile isBlank = l.takeWhile isBlank :=
        takeWhile_append_stop hstopB l
      rw [hdw] at hpsk
      rw [htw] at hsk
      have hbl : bl l = bl (l.takeWhile isBlank) + bl (l.dropWhile isBlank) := by
        rw [← bl_append, List.takeWhile_append_dropWhile]
      simp only
      cases hd : l.dropWhile isBlank with
      | nil =>
        rw [hd, List.nil_append] at hpsk
        cases rest with
        | nil =>
          rw [ite_eq_left (by rw [hpsk.nil]; exact Nat.le_refl _)]
          simp [readLines, readLine_blank hd, Agree]; exact hS
        | cons x r' =>
          have hx : x = '\n' := hlf x rfl
          subst hx
          have hlt' := hpsk.lt
          rw [ite_eq_right (by omega)]
          have h10 : (byteAt s (OPB.skipWs s i) == 10) = true := by
            rw [hpsk.byte_beq 10 (by decide)]; rfl
          rw [ite_eq_left h10, dite_eq_left (by omega)]
          have hp' := hpsk.cons
          rw [bl_ascii (by decide)] at hp'
          have _hlen : r'.length < n := by rw [← hn]; simp; omega
          have ih := lines_agree s base cap r'.length r' rfl (line := line + 1) hp' hS
          simp only [readLines, readLine_blank hd, restLines]
          revert ih
          cases readLines (splitLines r') <;> cases OPB.lines s base cap (OPB.skipWs s i + 1)
            (line + 1) st <;> simp [Agree]
      | cons c r1 =>
        rw [hd] at hpsk
        have hlt' := hpsk.lt
        rw [ite_eq_right (by omega)]
        have hcl : c ∈ l := (List.dropWhile_suffix isBlank).subset (by rw [hd]; simp)
        have hclf : c ≠ '\n' := fun h' => hlfl (h' ▸ hcl)
        have h10 : (byteAt s (OPB.skipWs s i) == 10) = false := by
          rw [hpsk.byte_beq 10 (by decide)]
          simp only [beq_eq_false_iff_ne]; intro h'; exact hclf ((char_eq_iff _ _).mpr h')
        rw [ite_eq_right (by simp [h10])]
        have h42 : (byteAt s (OPB.skipWs s i) == 42) = (c == '*') := by
          rw [hpsk.byte_beq 42 (by decide)]
          apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq, char_eq_iff]; exact Iff.rfl
        rw [h42]
        -- the end of the line
        have hend : ∀ {p}, p = i + bl l → Pos s p rest := by
          intro p hp'; rw [hp']; exact Pos.append hp
        have hrl : readLines (l :: (restLines rest)) =
            match readLine l, readLines (restLines rest) with
            | some st, some sts => some (st.toList ++ sts)
            | _, _ => none := rfl
        rw [hrl]
        -- after the line: the rest of the text from `p + 1`
        have hnext : ∀ {p : Nat} {st' : OPB.St} {S' : RState}, p = i + bl l → StRel base st' S' →
            Agree (if h2 : i < p + 1 then OPB.lines s base cap (p + 1) (line + 1) st'
              else .error "internal error: no progress")
              ((readLines (restLines rest)).bind fun sts => sts.foldlM (stmtStepChk base) S')
              (StRel base) := by
          intro p st' S' hp' hS'
          rw [dite_eq_left (by omega)]
          have hpr := hend hp'
          cases rest with
          | nil =>
            rw [lines_ge (by rw [hpr.nil]; omega)]
            simp [readLines, restLines, Agree]; exact hS'
          | cons x r' =>
            have hx : x = '\n' := hlf x rfl
            subst hx
            have hp'' := hpr.cons
            rw [bl_ascii (by decide)] at hp''
            have _hlen : r'.length < n := by rw [← hn]; simp; omega
            exact lines_agree s base cap r'.length r' rfl hp'' hS'
        by_cases hc : c = '*'
        · subst hc
          simp only [show ('*' == '*') = true from rfl, ite_true]
          have hrd : readLine l = some none := by simp [readLine, hd]
          rw [hrd]
          have hnolf : ∀ x ∈ ('*' :: r1), (x != '\n') = true := fun x hx => by
            have hxl : x ∈ l := (List.dropWhile_suffix isBlank).subset (by rw [hd]; exact hx)
            have : x ≠ '\n' := fun h' => hlfl (by rw [← h']; exact hxl)
            simpa using this
          have hle : OPB.lineEnd s (OPB.skipWs s i) = i + bl l := by
            have h1 := hpsk.lineEnd
            rw [takeWhile_append_stop (fun x hx => by rw [hlf x hx]; rfl),
              takeWhile_of_all hnolf] at h1
            rw [h1, hsk, hbl, hd, Nat.add_assoc]
          have := hnext (st' := st) hle hS
          revert this
          cases readLines (restLines rest) <;>
            cases (if h2 : i < OPB.lineEnd s (OPB.skipWs s i) + 1 then
              OPB.lines s base cap (OPB.lineEnd s (OPB.skipWs s i) + 1) (line + 1) st
              else .error "internal error: no progress") <;> simp [Agree]
        · have hc' : (c == '*') = false := by simpa using hc
          simp only [hc', Bool.false_eq_true, ite_false]
          have hrd : readLine l = (readStmt (tokens l)).map some := by
            simp [readLine, hd, hc]
          rw [hrd]
          -- the statement
          have hLA : LineAt s i l := ⟨rest, hp, hlf, hlfl⟩
          have hR0 := reads_tokens _ rfl hLA
          have hsk2 : OPB.skipWs s (OPB.skipWs s i) = OPB.skipWs s i := by
            rw [hpsk.skipWs.1]
            have hcb : isBlank c = false := dropWhile_head_ne hd
            simp [hcb]
          have hR := hR0.move (i' := OPB.skipWs s i) (by rw [readTok_eq, readTok_eq, hsk2])
          have hst := stmt_agree (cap := cap) hR hS
          revert hst
          cases readStmt (tokens l) with
          | none =>
            cases OPB.stmt s base cap (OPB.skipWs s i) st <;> simp [Agree]
          | some stm =>
            cases hchk : stmtStepChk base S stm with
            | none =>
              cases OPB.stmt s base cap (OPB.skipWs s i) st with
              | error msg =>
                intro _
                cases readLines (restLines rest) <;> simp [Agree, hchk]
              | ok r => simp [Agree, hchk]
            | some S' =>
              cases OPB.stmt s base cap (OPB.skipWs s i) st with
              | error msg => simp [Agree, hchk]
              | ok r =>
                obtain ⟨p, st'⟩ := r
                simp only [Agree, Option.bind_some, hchk]
                rintro ⟨rfl, hS'⟩
                have := hnext (p := i + bl l) rfl hS'
                revert this
                cases readLines (restLines rest) <;>
                  cases (if h2 : i < i + bl l + 1 then
                    OPB.lines s base cap (i + bl l + 1) (line + 1) st'
                    else .error "internal error: no progress") <;> simp [Agree, hchk]
    · rw [lines_ge (by omega)]
      have hr : r = [] := by
        have := hp.size; rw [← bl_eq_zero]; omega
      subst hr
      simp [splitLines, readLines, readLine, Agree]; exact hS
termination_by n => n

/-- The initial parser state, as lists. -/
def RState.init : RState := ⟨[], none, [], 0⟩

/-! ### The placement check against `fileOf` -/

theorem finishConstr_ne_nil (A : Acc) (r : Rel) (d : Int) : finishConstr A r d ≠ [] := by
  cases r <;> simp [finishConstr]

/-- A state after a statement fails the check for an objective. -/
def Started (S : RState) : Prop := (S.constrs.isEmpty && S.objective.isNone) = false

theorem started_constraint (base : Nat) (S : RState) (c : Constraint) :
    Started (stmtStep base S (.constraint c)) := by
  obtain ⟨ts, r, d⟩ := c
  simp only [Started, stmtStep, Bool.and_eq_false_iff]
  left
  simp [finishConstr_ne_nil]

theorem started_objective (base : Nat) (S : RState) (o : Objective) :
    Started (stmtStep base S (.objective o)) := by
  obtain ⟨m, ts, k⟩ := o
  simp [Started, stmtStep]

theorem foldlM_chk_started (base : Nat) : ∀ (sts : List Stmt) (S : RState), Started S →
    sts.foldlM (stmtStepChk base) S =
      (constraintsOf sts).map fun _ => sts.foldl (stmtStep base) S
  | [], S, _ => by simp [constraintsOf]
  | .objective o :: sts, S, hS => by
    simp only [Started] at hS
    simp [List.foldlM_cons, stmtStepChk, hS, constraintsOf]
  | .constraint c :: sts, S, _ => by
    have ih := foldlM_chk_started base sts _ (started_constraint base S c)
    simp only [List.foldlM_cons, stmtStepChk, Option.bind_eq_bind, Option.bind_some, ih,
      constraintsOf, Option.map_map, List.foldl_cons]
    rfl

/-- **The parser's placement check is `fileOf`.** -/
theorem foldlM_chk_init (base : Nat) (sts : List Stmt) :
    sts.foldlM (stmtStepChk base) RState.init =
      (fileOf sts).map fun _ => sts.foldl (stmtStep base) RState.init := by
  cases sts with
  | nil => simp [fileOf, constraintsOf]
  | cons st sts =>
    cases st with
    | objective o =>
      have ih := foldlM_chk_started base sts _ (started_objective base RState.init o)
      simp only [List.foldlM_cons, stmtStepChk, RState.init, List.isEmpty_nil,
        Option.isNone_none, Bool.and_self, ite_true, Option.bind_eq_bind, Option.bind_some]
      rw [show (⟨[], none, [], 0⟩ : RState) = RState.init from rfl, ih]
      simp only [fileOf, Option.map_map, List.foldl_cons]
      rfl
    | constraint c =>
      have ih := foldlM_chk_started base sts _ (started_constraint base RState.init c)
      simp only [List.foldlM_cons, stmtStepChk, Option.bind_eq_bind, Option.bind_some, ih]
      simp only [fileOf, constraintsOf, Option.map_map, List.foldl_cons]
      rfl

theorem constraintsOf_stmts : ∀ {sts : List Stmt} {cs : List Constraint},
    constraintsOf sts = some cs → cs.map .constraint = sts
  | [], cs, h => by simp only [constraintsOf, Option.some.injEq] at h; subst h; rfl
  | .objective _ :: _, _, h => by simp [constraintsOf] at h
  | .constraint c :: sts, cs, h => by
    simp only [constraintsOf, Option.map_eq_some_iff] at h
    obtain ⟨cs', h1, rfl⟩ := h
    simp [constraintsOf_stmts h1]

/-- The statements of the file of a list of statements are that list. -/
theorem stmts_of_fileOf {sts : List Stmt} {F : File} (h : fileOf sts = some F) :
    F.stmts = sts := by
  unfold fileOf at h
  split at h
  · rename_i o sts'
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨cs, h1, rfl⟩ := h
    simp [File.stmts, constraintsOf_stmts h1]
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨cs, h1, rfl⟩ := h
    simp [File.stmts, constraintsOf_stmts h1]

theorem parseWith_agree (s : String) (base : Nat) :
    Agree (OPB.parseWith s base) (readFile s)
      (fun st F => StRel base st (F.stmts.foldl (stmtStep base) RState.init)) := by
  unfold OPB.parseWith readFile
  have h := lines_agree s base (min (2 ^ 25) (s.utf8ByteSize / 2 + 2)) _ _ rfl
    (i := 0) (line := 1) (st := {}) (S := RState.init) (Pos.start s)
    ⟨namesOK_empty base, fun k hk => by simp at hk, rfl, rfl, rfl⟩
  revert h
  cases readLines (splitLines s.toList) with
  | none =>
    cases OPB.lines s base (min (2 ^ 25) (s.utf8ByteSize / 2 + 2)) 0 1 {} <;> simp [Agree]
  | some sts =>
    simp only [Option.bind_some]
    rw [foldlM_chk_init]
    cases hf : fileOf sts with
    | none =>
      cases OPB.lines s base (min (2 ^ 25) (s.utf8ByteSize / 2 + 2)) 0 1 {} <;> simp [Agree]
    | some F =>
      cases OPB.lines s base (min (2 ^ 25) (s.utf8ByteSize / 2 + 2)) 0 1 {} <;>
        simp [Agree, stmts_of_fileOf hf]

/-! ### From the parser's fold to the specification's normal form -/

theorem nameStep_fold_ext : ∀ (l : List String) (seen : List String),
    ∃ extra, l.foldl nameStep seen = seen ++ extra
  | [], seen => ⟨[], by simp⟩
  | x :: l, seen => by
    obtain ⟨e1, h1⟩ := nameStep_fold_ext l (nameStep seen x)
    simp only [List.foldl_cons, h1]
    unfold nameStep
    split
    · exact ⟨x :: e1, by simp⟩
    · exact ⟨e1, rfl⟩

theorem idxB_ext {b : Nat} {seen fin : List String} (h : ∃ extra, fin = seen ++ extra) {x : String}
    (hx : (xIndex? x).isSome ∨ x ∈ seen) : idxB b seen x = idxB b fin x := by
  obtain ⟨extra, rfl⟩ := h
  unfold idxB
  cases hxi : xIndex? x with
  | some i => rfl
  | none =>
    simp only [hxi, Option.isSome_none, Bool.false_eq_true, false_or] at hx
    rw [List.idxOf_append, ite_eq_left hx]

theorem mem_nameStep (seen : List String) (x : String) :
    (xIndex? x).isSome ∨ x ∈ nameStep seen x := by
  unfold nameStep
  cases hxi : xIndex? x with
  | some i => left; rfl
  | none =>
    right
    split <;> simp_all

theorem ext_trans {a b c : List String} (h1 : ∃ e, b = a ++ e) (h2 : ∃ e, c = b ++ e) :
    ∃ e, c = a ++ e := by
  obtain ⟨e1, rfl⟩ := h1; obtain ⟨e2, rfl⟩ := h2; exact ⟨e1 ++ e2, by simp⟩

theorem lit_congr {f g : String → Nat} {t : RawTerm} (h : f t.name = g t.name) :
    t.lit f = t.lit g := by simp [RawTerm.lit, h]

/-- The negative and positive parts of the coefficients. -/
def negAbs (ts : List RawTerm) : Nat := (ts.map fun t => if t.coeff < 0 then t.coeff.natAbs else 0).sum
def posAbs (ts : List RawTerm) : Nat := (ts.map fun t => if t.coeff < 0 then 0 else t.coeff.natAbs).sum

theorem terms_fold (b : Nat) : ∀ (ts : List RawTerm) (A0 : Acc),
    let A := ts.foldl (stepAcc b) A0
    A.seen = (ts.map (·.name)).foldl nameStep A0.seen ∧
    A.maxX = (ts.map (·.name)).foldl xStep A0.maxX ∧
    A.nsum = A0.nsum + negAbs ts ∧ A.psum = A0.psum + posAbs ts ∧
    ∀ fin, (∃ e, fin = A.seen ++ e) →
      A.acc = (ts.map fun t => normTerm t.coeff (t.lit (idxB b fin))).reverse ++ A0.acc
  | [], A0 => by simp [negAbs, posAbs]
  | t :: ts, A0 => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := terms_fold b ts (stepAcc b A0 t)
    simp only [List.foldl_cons, List.map_cons]
    refine ⟨h1, h2, ?_, ?_, fun fin hfin => ?_⟩
    · rw [h3]; simp only [stepAcc, negAbs, List.map_cons, List.sum_cons]; split <;> omega
    · rw [h4]; simp only [stepAcc, posAbs, List.map_cons, List.sum_cons]; split <;> omega
    · rw [h5 fin hfin]
      simp only [stepAcc, List.reverse_cons, List.append_assoc, List.singleton_append]
      congr 2
      rw [lit_congr (idxB_ext (ext_trans (by rw [h1]; exact nameStep_fold_ext _ _) hfin)
        (mem_nameStep A0.seen t.name))]

theorem normTerm_neg (c : Int) (l : Sat.PB.Literal) : normTerm (-c) l = flipT (normTerm c l) := by
  unfold normTerm flipT
  rcases Int.lt_trichotomy c 0 with h | h | h
  · rw [ite_eq_left (by omega : (0 : Int) ≤ -c), ite_eq_right (by omega : ¬ (0 : Int) ≤ c)]
    rw [ite_eq_right (by simp; omega)]
    cases l <;> rfl
  · subst h; simp
  · rw [ite_eq_right (by omega : ¬ (0 : Int) ≤ -c), ite_eq_left (by omega : (0 : Int) ≤ c)]
    rw [ite_eq_right (by simp; omega), Int.neg_neg]

theorem negAbs_negTerms (ts : List RawTerm) : negAbs (negTerms ts) = posAbs ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [negAbs, posAbs, negTerms, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; congr 1; split <;> split <;> omega

theorem negSum_eq (ts : List RawTerm) : negSum ts = -(negAbs ts : Int) := by
  induction ts with
  | nil => simp [negSum, negAbs]
  | cons t ts ih =>
    simp only [negSum, negAbs, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; split <;> omega

theorem negSum_negTerms (ts : List RawTerm) : negSum (negTerms ts) = -(posAbs ts : Int) := by
  induction ts with
  | nil => simp [negSum, posAbs, negTerms]
  | cons t ts ih =>
    simp only [negSum, posAbs, negTerms, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; split <;> omega

theorem map_negTerms (F : String → Nat) (ts : List RawTerm) :
    (negTerms ts).map (fun t => normTerm t.coeff (t.lit F)) =
      (ts.map fun t => normTerm t.coeff (t.lit F)).map flipT := by
  simp [negTerms, normTerm_neg, RawTerm.lit]

/-- The constraints of a statement (none for an objective). -/
def normStmt (idx : String → Nat) : Stmt → List Sat.PB.Constr
  | .constraint c => normConstraint idx c
  | .objective _ => []

/-- The last objective of a list of statements. -/
def lastObjective : List Stmt → Option Objective
  | [] => none
  | .objective o :: sts => (lastObjective sts).or (some o)
  | .constraint _ :: sts => lastObjective sts

theorem stmts_fold (b : Nat) : ∀ (sts : List Stmt) (S : RState),
    let R := sts.foldl (stmtStep b) S
    R.seen = (termNames sts).foldl nameStep S.seen ∧
    R.maxX = (termNames sts).foldl xStep S.maxX ∧
    ∀ fin, (∃ e, fin = R.seen ++ e) →
      R.constrs = S.constrs ++ sts.flatMap (normStmt (idxB b fin)) ∧
      R.objective = ((lastObjective sts).map (normObjective (idxB b fin))).or S.objective
  | [], S => by simp [termNames, lastObjective]
  | st :: sts, S => by
    obtain ⟨h1, h2, h3⟩ := stmts_fold b sts (stmtStep b S st)
    simp only [List.foldl_cons]
    have htn : termNames (st :: sts) = st.terms.map (·.name) ++ termNames sts := by
      simp [termNames]
    obtain ⟨a1, a2, a3, a4, a5⟩ := terms_fold b st.terms ⟨[], 0, 0, S.seen, S.maxX⟩
    have hseen : (stmtStep b S st).seen = (st.terms.map (·.name)).foldl nameStep S.seen := by
      rcases st with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> simp only [stmtStep, Stmt.terms] at a1 ⊢ <;> exact a1
    have hmax : (stmtStep b S st).maxX = (st.terms.map (·.name)).foldl xStep S.maxX := by
      rcases st with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> simp only [stmtStep, Stmt.terms] at a2 ⊢ <;> exact a2
    refine ⟨by rw [h1, htn, List.foldl_append, hseen], by rw [h2, htn, List.foldl_append, hmax],
      fun fin hfin => ?_⟩
    obtain ⟨h3a, h3b⟩ := h3 fin hfin
    have hfin' : ∃ e, fin = (st.terms.foldl (stepAcc b) ⟨[], 0, 0, S.seen, S.maxX⟩).seen ++ e := by
      refine ext_trans ?_ hfin
      rw [h1, a1, hseen]
      exact nameStep_fold_ext _ _
    have hacc := a5 fin hfin'
    simp only [List.append_nil] at hacc
    rw [h3a, h3b]
    cases st with
    | constraint c =>
      obtain ⟨ts, r, d⟩ := c
      simp only [Stmt.terms] at hacc a3 a4
      refine ⟨?_, ?_⟩
      · simp only [stmtStep, List.flatMap_cons, List.append_assoc, normStmt]
        congr 2
        simp only [finishConstr, hacc, a3, a4, List.reverse_reverse, Nat.zero_add]
        cases r <;> simp [normConstraint, geForm, negSum_eq, negAbs_negTerms,
          map_negTerms] <;> (try constructor) <;> (try congr 1) <;> omega
      · simp only [stmtStep, lastObjective]
    | objective o =>
      obtain ⟨m, ts, k⟩ := o
      simp only [Stmt.terms] at hacc a3 a4
      refine ⟨?_, ?_⟩
      · simp [stmtStep, normStmt]
      · simp only [stmtStep, lastObjective]
        cases hl : lastObjective sts with
        | some o => simp
        | none =>
          simp only [Option.map_none, Option.or_some, Option.map_some]
          congr 1
          simp only [finishObj, normObjective, hacc, a3, a4, List.reverse_reverse, Nat.zero_add]
          cases m <;> simp [negSum_eq, negAbs_negTerms, map_negTerms] <;> omega

theorem normConstraint_congr {f g : String → Nat} {c : Constraint}
    (h : ∀ t ∈ c.terms, f t.name = g t.name) : normConstraint f c = normConstraint g c := by
  have hm : ∀ ts : List RawTerm, (∀ t ∈ ts, f t.name = g t.name) →
      ts.map (fun t => normTerm t.coeff (t.lit f)) = ts.map (fun t => normTerm t.coeff (t.lit g)) :=
    fun ts h => List.map_congr_left fun t ht => by rw [lit_congr (h t ht)]
  have hn : ∀ ts : List RawTerm, (∀ t ∈ ts, f t.name = g t.name) →
      ∀ t ∈ negTerms ts, f t.name = g t.name := fun ts h t ht => by
    simp only [negTerms, List.mem_map] at ht
    obtain ⟨t', h1, rfl⟩ := ht; exact h t' h1
  obtain ⟨ts, r, d⟩ := c
  simp only at h
  cases r <;> simp [normConstraint, geForm, hm ts h, hm _ (hn ts h)]

theorem normObjective_congr {f g : String → Nat} {o : Objective}
    (h : ∀ t ∈ o.terms, f t.name = g t.name) : normObjective f o = normObjective g o := by
  obtain ⟨m, ts, k⟩ := o
  simp only at h
  have hm : ∀ ts : List RawTerm, (∀ t ∈ ts, f t.name = g t.name) →
      ts.map (fun t => normTerm t.coeff (t.lit f)) = ts.map (fun t => normTerm t.coeff (t.lit g)) :=
    fun ts h => List.map_congr_left fun t ht => by rw [lit_congr (h t ht)]
  have hn : ∀ t ∈ negTerms ts, f t.name = g t.name := fun t ht => by
    simp only [negTerms, List.mem_map] at ht
    obtain ⟨t', h1, rfl⟩ := ht; exact h t' h1
  cases m <;> simp [normObjective, hm ts h, hm _ hn]

theorem flatMap_congr' {α β} {f g : α → List β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) →
    l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.flatMap_cons, h a List.mem_cons_self,
      flatMap_congr' fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem flatMap_normStmt (idx : String → Nat) (F : File) :
    F.stmts.flatMap (normStmt idx) = F.constraints.flatMap (normConstraint idx) := by
  cases ho : F.objective <;> simp [File.stmts, ho, normStmt, List.flatMap_map]

theorem lastObjective_constraints : ∀ cs : List Constraint,
    lastObjective (cs.map .constraint) = none
  | [] => rfl
  | _ :: cs => by simp [lastObjective, lastObjective_constraints cs]

theorem lastObjective_stmts (F : File) : lastObjective F.stmts = F.objective := by
  cases ho : F.objective <;>
    simp [File.stmts, ho, lastObjective, lastObjective_constraints]

/-- The instance from the parser state of a run with base `b`, when the index
map of that run agrees with the variable table on the names of the file. -/
theorem instance_of_run {F : File} {b : Nat} {st : OPB.St}
    (hS : StRel b st (F.stmts.foldl (stmtStep b) RState.init))
    (hidx : ∀ x ∈ termNames F.stmts, idxB b (otherNames F.stmts) x = varIndex F.stmts x)
    (hnames : ∀ k, k < (otherNames F.stmts).length → b + k = xBound F.stmts + k) :
    ({ numVars := st.maxX + st.order.size, constrs := st.constrs, objective := st.objective,
       names := st.order.toList } : OPBInstance) = instanceOf F := by
  obtain ⟨⟨hN1, -, -⟩, -, hM, hC, hO⟩ := hS
  obtain ⟨f1, f2, f3⟩ := stmts_fold b F.stmts RState.init
  have f1' : (F.stmts.foldl (stmtStep b) RState.init).seen = otherNames F.stmts := f1
  have f2' : (F.stmts.foldl (stmtStep b) RState.init).maxX = xBound F.stmts := f2
  obtain ⟨g1, g2⟩ := f3 _ ⟨[], (List.append_nil _).symm⟩
  rw [f1'] at g1 g2 hN1
  have g1' : (F.stmts.foldl (stmtStep b) RState.init).constrs =
      F.constraints.flatMap (normConstraint (idxB b (otherNames F.stmts))) := by
    rw [g1, ← flatMap_normStmt]; rfl
  have g2' : (F.stmts.foldl (stmtStep b) RState.init).objective =
      F.objective.map (normObjective (idxB b (otherNames F.stmts))) := by
    rw [g2, lastObjective_stmts]; cases F.objective <;> rfl
  have hcon : ∀ c ∈ F.constraints, normConstraint (idxB b (otherNames F.stmts)) c =
      normConstraint (varIndex F.stmts) c :=
    fun c hc => normConstraint_congr fun t ht =>
      hidx _ (OPBSpec.mem_termNames (OPBSpec.constraint_mem_stmts hc)
        (by simpa [Stmt.terms] using ht))
  have hobj : F.objective.map (normObjective (idxB b (otherNames F.stmts))) =
      F.objective.map (normObjective (varIndex F.stmts)) := by
    cases hl : F.objective with
    | none => rfl
    | some o =>
      simp only [Option.map_some, Option.some.injEq]
      exact normObjective_congr fun t ht =>
        hidx _ (OPBSpec.mem_termNames (OPBSpec.objective_mem_stmts hl)
          (by simpa [Stmt.terms] using ht))
  unfold instanceOf
  congr 1
  · rw [hM, f2', ← Array.length_toList, hN1, List.length_mapIdx]
  · rw [← Array.toArray_toList (xs := st.constrs), hC, g1', flatMap_congr' hcon]
  · rw [hO, g2', hobj]
  · rw [hN1]
    unfold nameTable
    apply List.ext_getElem (by simp)
    intro k h1 h2
    simp only [List.getElem_mapIdx, Prod.mk.injEq, true_and]
    exact hnames k (by simpa using h1)

/-- **The parser refines the specification**: `parseOPBNamed` succeeds
exactly when the specification reader does, with the same instance. -/
theorem parseOPBNamed_toOption (s : String) : (parseOPBNamed s).toOption = opbSpec s := by
  have h0 := parseWith_agree s 0
  unfold parseOPBNamed opbSpec
  cases hr : readFile s with
  | none =>
    rw [hr] at h0
    revert h0
    cases OPB.parseWith s 0 <;> simp [Agree, Except.toOption, bind, Except.bind]
  | some F =>
    rw [hr] at h0
    revert h0
    cases hp : OPB.parseWith s 0 with
    | error msg => simp [Agree]
    | ok st0 =>
      intro h0
      simp only [Agree] at h0
      have hS0 := h0
      obtain ⟨⟨hN1, -, -⟩, -, hM, -, -⟩ := h0
      obtain ⟨f1, f2, -⟩ := stmts_fold 0 F.stmts RState.init
      have f1' : (F.stmts.foldl (stmtStep 0) RState.init).seen = otherNames F.stmts := f1
      have f2' : (F.stmts.foldl (stmtStep 0) RState.init).maxX = xBound F.stmts := f2
      have hxb : st0.maxX = xBound F.stmts := by rw [hM, f2']
      have hon : st0.order.toList = (otherNames F.stmts).mapIdx fun k x => (x, 0 + k) := by
        rw [hN1, f1']
      simp only [bind, Except.bind, pure, Except.pure]
      by_cases hc : (st0.order.isEmpty || st0.maxX == 0) = true
      · rw [ite_eq_left hc]
        simp only [Except.toOption, Option.map_some, Option.some.injEq]
        have hc' : otherNames F.stmts = [] ∨ xBound F.stmts = 0 := by
          simp only [Bool.or_eq_true, Array.isEmpty_iff, beq_iff_eq] at hc
          rcases hc with h | h
          · left
            have := congrArg Array.toList h
            rw [hon] at this
            simpa using this
          · right; rw [← hxb, h]
        refine instance_of_run hS0 (fun x hx => ?_) (fun k hk => ?_)
        · unfold idxB varIndex
          cases hxi : xIndex? x with
          | some i => rfl
          | none =>
            rcases hc' with h | h
            · have := OPBSpec.nameStep_fold_mem _ [] x hx hxi
              exact absurd (show x ∈ otherNames F.stmts from this) (by rw [h]; simp)
            · simp [h]
        · rcases hc' with h | h
          · rw [h] at hk; simp at hk
          · rw [h]
      · rw [ite_eq_right hc]
        have h1 := parseWith_agree s st0.maxX
        rw [hr] at h1
        revert h1
        cases hp1 : OPB.parseWith s st0.maxX with
        | error msg => simp [Agree]
        | ok st1 =>
          intro h1
          simp only [Agree] at h1
          simp only [Except.toOption, Option.map_some, Option.some.injEq]
          rw [hxb] at h1
          refine instance_of_run h1 (fun x _ => ?_) (fun k _ => rfl)
          unfold idxB varIndex
          cases xIndex? x <;> rfl

/-- **Parser soundness against the specification**: a successful parse is the
instance the specification reads from the text. -/
theorem parseOPBNamed_denotes {s : String} {I : OPBInstance} (h : parseOPBNamed s = .ok I) :
    OPBDenotes s I := by
  have := parseOPBNamed_toOption s
  rw [h] at this
  exact this.symm

/-- **Parser completeness against the specification**: the parser accepts
every text the specification reads, with the same instance. -/
theorem parseOPBNamed_of_denotes {s : String} {I : OPBInstance} (h : OPBDenotes s I) :
    parseOPBNamed s = .ok I := by
  have := parseOPBNamed_toOption s
  unfold OPBDenotes at h
  rw [h] at this
  revert this
  cases parseOPBNamed s <;> simp [Except.toOption]

/-- A parse that the checker proves unsatisfiable: no assignment of the
variable names satisfies the constraints of the text. -/
theorem parseOPBNamed_unsat {s : String} {I : OPBInstance} (h : parseOPBNamed s = .ok I)
    (hu : PBCatcher.Reflect.formulaUnsat I.constrs) : OPBUnsat s :=
  (parseOPBNamed_denotes h).unsat hu

/-- A parse that the checker proves satisfiable: some assignment of the
variable names satisfies the constraints of the text. -/
theorem parseOPBNamed_sat {s : String} {I : OPBInstance} (h : parseOPBNamed s = .ok I)
    (hs : PBCatcher.Reflect.formulaSatisfiable I.constrs) : OPBSatisfiable s :=
  (parseOPBNamed_denotes h).satisfiable hs

/-- Checker bounds on the normalized objective of a `min:` text are bounds on
its minimum. -/
theorem parseOPBNamed_minBounds {s : String} {I : OPBInstance} (h : parseOPBNamed s = .ok I)
    {o : OPBObjective} (ho : I.objective = some o) (hm : o.fromMax = false) {lb ub : Option Int}
    (hb : PBCatcher.Reflect.formulaBounds I.constrs I.objTerms I.objOffset lb ub) :
    OPBMinBounds s lb ub :=
  (parseOPBNamed_denotes h).minBounds ho hm hb

/-- Checker bounds `-ub`, `-lb` on the normalized objective of a `max:` text
(the negated objective) are the bounds `lb`, `ub` on its maximum. -/
theorem parseOPBNamed_maxBounds {s : String} {I : OPBInstance} (h : parseOPBNamed s = .ok I)
    {o : OPBObjective} (ho : I.objective = some o) (hm : o.fromMax = true) {lb ub : Option Int}
    (hb : PBCatcher.Reflect.formulaBounds I.constrs I.objTerms I.objOffset
      (ub.map (- ·)) (lb.map (- ·))) :
    OPBMaxBounds s lb ub :=
  (parseOPBNamed_denotes h).maxBounds ho hm hb

end PBCatcher.OPBRefine
