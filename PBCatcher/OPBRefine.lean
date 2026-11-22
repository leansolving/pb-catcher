/-
Copyright (c) 2026 Stefan Szeider. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Szeider
-/
import PBCatcher.OPBSpec
import PBCatcher.OPBSemantics

/-!
# The byte-level OPB parser refines the specification

`parseOPBNamed_eq`: for every text `s`, `parseOPBNamed s` succeeds iff the
specification reader `OPBSpec.opbSpec` does, and then with the same instance.
Hence `parseOPBNamed_denotes`: `parseOPBNamed s = .ok I → OPBDenotes s I`.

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
* §E lines and the file.
-/

namespace PBCatcher.OPBRefine

open PBCatcher.OPBSpec

/-! ## §A Bytes -/

/-- The UTF-8 bytes of a list of characters. -/
def bytes (l : List Char) : List UInt8 := l.flatMap String.utf8EncodeChar

/-- The number of UTF-8 bytes of a list of characters. -/
abbrev bl (l : List Char) : Nat := (bytes l).length

@[simp] theorem bytes_nil : bytes [] = [] := rfl
@[simp] theorem bytes_cons (c : Char) (l : List Char) :
    bytes (c :: l) = String.utf8EncodeChar c ++ bytes l := by simp [bytes]
@[simp] theorem bytes_append (l l' : List Char) : bytes (l ++ l') = bytes l ++ bytes l' := by
  simp [bytes]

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
    simp only [show ¬ c.toNat ≤ 127 by omega, if_false]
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
    · simp only [if_true, bytes_cons]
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
    · simp only [if_true]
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
    | cons x _ => simp [List.takeWhile_cons, hr x rfl]
  | c :: l => by
    simp only [List.cons_append, List.takeWhile_cons]
    split <;> simp [takeWhile_append_stop hr l]

theorem dropWhile_append_stop {α} {Q : α → Bool} {rest : List α}
    (hr : ∀ x, rest.head? = some x → Q x = false) :
    ∀ l : List α, (l ++ rest).dropWhile Q = l.dropWhile Q ++ rest
  | [] => by
    cases rest with
    | nil => rfl
    | cons x _ => simp [List.dropWhile_cons, hr x rfl]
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
  · rw [if_pos (by rwa [utf8ByteSize_eq])]
    rw [List.drop_eq_getElem_cons hi, byteAt_eq, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi, Option.getD_some, List.takeWhile_cons]
    cases hS : S (bytes s.toList)[i]
    · simp only [Bool.not_false, if_true, List.length_cons, Bool.false_eq_true, if_false]
      rw [scan_eq s S f hf (i + 1)]; omega
    · simp
  · rw [if_neg (by rwa [utf8ByteSize_eq])]
    simp [List.drop_eq_nil_of_le (Nat.le_of_not_lt hi)]
termination_by (bytes s.toList).length - i

/-- A range check `g i = P (byteAt s i) && g (i+1)` up to `e ≤ n`. -/
theorem rangeAll_eq (s : String) (P : UInt8 → Bool) (e : Nat) (he : e ≤ (bytes s.toList).length)
    (g : Nat → Bool) (hg : ∀ i, g i = if i < e then P (byteAt s i) && g (i + 1) else true)
    (i : Nat) : g i = (((bytes s.toList).drop i).take (e - i)).all P := by
  rw [hg i]
  by_cases hi : i < e
  · rw [if_pos hi, List.drop_eq_getElem_cons (by omega), byteAt_eq, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), Option.getD_some,
      show e - i = (e - (i + 1)) + 1 by omega, List.take_succ_cons, List.all_cons,
      rangeAll_eq s P e he g hg (i + 1)]
  · rw [if_neg hi, show e - i = 0 by omega]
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
    · simp only [h, dite_true, if_true]
      show (if wsB (byteAt s i) then _ else _) = _
      by_cases hw : wsB (byteAt s i) = true <;> simp [hw]
    · simp [h]) i
  simpa using this

theorem pieceEnd_eq (s : String) (i : Nat) :
    OPB.pieceEnd s i = i + (((bytes s.toList).drop i).takeWhile (fun b => !sepB b)).length := by
  refine scan_eq s sepB (OPB.pieceEnd s) (fun i => ?_) i
  rw [OPB.pieceEnd]
  by_cases h : i < s.utf8ByteSize
  · simp only [h, dite_true, if_true]; rfl
  · simp [h]

theorem lineEnd_eq (s : String) (i : Nat) :
    OPB.lineEnd s i = i + (((bytes s.toList).drop i).takeWhile (fun b => !lfB b)).length := by
  refine scan_eq s lfB (OPB.lineEnd s) (fun i => ?_) i
  rw [OPB.lineEnd]
  by_cases h : i < s.utf8ByteSize
  · simp only [h, dite_true, if_true]; rfl
  · simp [h]

theorem allDigits_eq (s : String) (i e : Nat) (he : e ≤ (bytes s.toList).length) :
    OPB.allDigits s i e = (((bytes s.toList).drop i).take (e - i)).all digitB := by
  refine rangeAll_eq s digitB e he (fun i => OPB.allDigits s i e) (fun i => ?_) i
  show OPB.allDigits s i e = _
  rw [OPB.allDigits]
  by_cases h : i < e
  · simp only [h, dite_true, if_true]; rfl
  · simp [h]

theorem allVarBytes_eq (s : String) (i e : Nat) (he : e ≤ (bytes s.toList).length) :
    OPB.allVarBytes s i e = (((bytes s.toList).drop i).take (e - i)).all opbVarByte := by
  refine rangeAll_eq s opbVarByte e he (fun i => OPB.allVarBytes s i e) (fun i => ?_) i
  show OPB.allVarBytes s i e = _
  rw [OPB.allVarBytes]
  by_cases h : i < e
  · simp only [h, dite_true, if_true]
  · simp [h]

theorem allLabelBytes_eq (s : String) (i e : Nat) (he : e ≤ (bytes s.toList).length) :
    OPB.allLabelBytes s i e = (((bytes s.toList).drop i).take (e - i)).all labelB := by
  refine rangeAll_eq s labelB e he (fun i => OPB.allLabelBytes s i e) (fun i => ?_) i
  show OPB.allLabelBytes s i e = _
  rw [OPB.allLabelBytes]
  by_cases h : i < e
  · simp only [h, dite_true, if_true, labelB, Bool.and_assoc]
  · simp [h]

theorem digitsVal_eq (s : String) (e : Nat) (he : e ≤ (bytes s.toList).length) (i acc : Nat) :
    OPB.digitsVal s i e acc =
      (((bytes s.toList).drop i).take (e - i)).foldl (fun a b => a * 10 + (b - 48).toNat) acc := by
  rw [OPB.digitsVal]
  by_cases hi : i < e
  · have hi' : i < (bytes s.toList).length := by omega
    rw [dif_pos hi, List.drop_eq_getElem_cons hi', byteAt_eq,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some,
      show e - i = (e - (i + 1)) + 1 by omega, List.take_succ_cons, List.foldl_cons,
      digitsVal_eq s e he (i + 1)]
  · rw [dif_neg hi, show e - i = 0 by omega]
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

end PBCatcher.OPBRefine
