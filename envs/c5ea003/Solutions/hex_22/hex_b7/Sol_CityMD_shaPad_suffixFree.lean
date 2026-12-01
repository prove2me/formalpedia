-- Prove2me | solution 1 for CityMD.shaPad_suffixFree
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-01T00:12:52.163151+00:00
-- url     : https://prove2.me/submissions/5be850ca-4def-4cb7-aaab-fff7fc400f7a

import Mathlib
import Definitions.hex_b2.hex_cf.Def_CityMD

open CityMD

namespace CityMDSha

lemma blocks_cons (w : ℕ) (hw : 0 < w) (l : List Bool) (n : ℕ) (hn : l.length = w * (n + 1)) :
    blocks w l = (fun j : Fin w => l.getD j false) :: blocks w (l.drop w) := by
  have hlen : (l.drop w).length = w * n := by
    rw [List.length_drop, hn, Nat.mul_succ]; omega
  unfold blocks
  rw [hn, hlen, Nat.mul_div_cancel_left _ hw, Nat.mul_div_cancel_left _ hw, List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, zero_mul, zero_add, List.cons.injEq, true_and]
  apply List.map_congr_left
  intro i _
  funext j
  simp only [Function.comp, List.getD_eq_getElem?_getD, List.getElem?_drop]
  congr 2; rw [Nat.succ_mul]; ring

lemma ofFn_getD (w : ℕ) (l : List Bool) (h : w ≤ l.length) :
    List.ofFn (fun j : Fin w => l.getD j false) = l.take w := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_ofFn, List.getElem_take, List.getD_eq_getElem?_getD]
    simp at h1
    rw [List.getElem?_eq_getElem (by omega)]; rfl

lemma blocks_flatten (w : ℕ) (hw : 0 < w) (l : List Bool) (hl : w ∣ l.length) :
    ((blocks w l).map List.ofFn).flatten = l := by
  obtain ⟨n, hn⟩ := hl
  induction n generalizing l with
  | zero => simp at hn; subst hn; simp [blocks]
  | succ n ih =>
    have hlen : (l.drop w).length = w * n := by
      rw [List.length_drop, hn, Nat.mul_succ]; omega
    rw [blocks_cons w hw l n hn, List.map_cons, List.flatten_cons, ih _ hlen,
      ofFn_getD w l (by rw [hn, Nat.mul_succ]; omega), List.take_append_drop]

/-- The padded bit string. -/
def padBits (w ℓ : ℕ) (m : List Bool) : List Bool :=
  m ++ [true] ++ List.replicate ((w - (m.length + 1 + ℓ) % w) % w) false ++ bitsBE ℓ m.length

lemma shaPad_eq (w ℓ : ℕ) (m : List Bool) : shaPad w ℓ m = blocks w (padBits w ℓ m) := rfl

lemma padBits_len (w ℓ : ℕ) (hw : 0 < w) (m : List Bool) : w ∣ (padBits w ℓ m).length := by
  have e : (padBits w ℓ m).length =
      (m.length + 1 + ℓ) + (w - (m.length + 1 + ℓ) % w) % w := by
    simp [padBits, bitsBE]; ring
  rw [e, Nat.dvd_iff_mod_eq_zero]
  set a := m.length + 1 + ℓ
  have h1 : a % w < w := Nat.mod_lt _ hw
  rcases Nat.eq_zero_or_pos (a % w) with h0 | h0
  · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.add_zero]; exact h0
  · rw [Nat.mod_eq_of_lt (by omega : w - a % w < w), Nat.add_mod,
      Nat.mod_eq_of_lt (by omega : w - a % w < w), show a % w + (w - a % w) = w by omega,
      Nat.mod_self]

lemma bitsBE_inj (ℓ n n' : ℕ) (hn : n < 2 ^ ℓ) (hn' : n' < 2 ^ ℓ)
    (h : bitsBE ℓ n = bitsBE ℓ n') : n = n' := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < ℓ
  · have := congrArg (fun l => l.reverse) h
    simp only [bitsBE, List.map_reverse, List.reverse_reverse] at this
    have := congrArg (fun l => l[i]?) this
    simpa [List.getElem?_map, List.getElem?_range hi] using this
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hn' (Nat.pow_le_pow_right (by norm_num) (by omega)))]

lemma bitsBE_len (ℓ n : ℕ) : (bitsBE ℓ n).length = ℓ := by simp [bitsBE]

theorem main (w ℓ : ℕ) (hw : 0 < w) :
    SuffixFree (fun m : {m : List Bool // m.length < 2 ^ ℓ} => shaPad w ℓ m.1) := by
  rintro ⟨m, hm⟩ ⟨m', hm'⟩ hne hs
  simp only [shaPad_eq] at hs
  have hs2 := (hs.map List.ofFn).flatten
  rw [blocks_flatten w hw _ (padBits_len w ℓ hw m),
    blocks_flatten w hw _ (padBits_len w ℓ hw m')] at hs2
  have e1 : ∀ (a b : List Bool), b.length = ℓ → (a ++ b).drop ((a ++ b).length - ℓ) = b := by
    intro a b hb
    rw [List.length_append, hb, Nat.add_sub_cancel, List.drop_left]
  have hl : bitsBE ℓ m.length = bitsBE ℓ m'.length := by
    obtain ⟨t, ht⟩ := hs2
    have := congrArg (fun l => l.drop (l.length - ℓ)) ht
    simp only [padBits] at this
    rw [← List.append_assoc t, e1 _ _ (bitsBE_len _ _), e1 _ _ (bitsBE_len _ _)] at this
    exact this
  have hlen := bitsBE_inj ℓ _ _ hm hm' hl
  apply hne
  have hpl : (padBits w ℓ m).length = (padBits w ℓ m').length := by
    simp [padBits, bitsBE, hlen]
  have heq := hs2.eq_of_length hpl
  have := congrArg (fun l => l.take m.length) heq
  simp only [padBits, List.append_assoc] at this
  rw [List.take_left' rfl, List.take_left' hlen.symm] at this
  exact Subtype.ext this

end CityMDSha

theorem solution (w ℓ : ℕ) (hw : 0 < w) :
    SuffixFree (fun m : {m : List Bool // m.length < 2 ^ ℓ} => shaPad w ℓ m.1) :=
  CityMDSha.main w ℓ hw
