-- Prove2me | solution 1 for BorelGraphMission.planeWord_commonSubsequence
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-07T08:54:49.947134+00:00
-- url     : https://prove2.me/submissions/9db0b0d3-7328-43ac-a7f5-042cf39be986

import Definitions.hex_fd.hex_6b.Def_BorelGraphMissionWords
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace BorelGraphMission

universe u

private def planeKey {p : ℕ} (t : ZMod p) (x : ZMod p × ZMod p × ZMod p) : ZMod p :=
  2 * t * x.1 + x.2.1

private theorem planeWord_key_val {p : ℕ} (hp : 0 < p)
    (a : ZMod p × ZMod p) (i : Fin (p ^ 2)) :
    (planeKey a.1 (planeWord p a i)).val = i.val / p := by
  have hlt : i.val / p < p := (Nat.div_lt_iff_lt_mul hp).2 (by
    simpa [pow_two] using i.isLt)
  have hkey : planeKey a.1 (planeWord p a i) = ((i.val / p : ℕ) : ZMod p) := by
    simp only [planeKey, planeWord]
    ring
  rw [hkey, ZMod.val_natCast_of_lt hlt]

private theorem planeWord_equation {p : ℕ} (a : ZMod p × ZMod p) (i : Fin (p ^ 2)) :
    a.1 ^ 2 * (planeWord p a i).1 + a.1 * (planeWord p a i).2.1 +
      (planeWord p a i).2.2 = a.2 := by
  simp only [planeWord]
  ring

private theorem planeWord_pos_eq {p : ℕ} (hp : 0 < p) (a : ZMod p × ZMod p)
    {i j : Fin (p ^ 2)} (hkey : i.val / p = j.val / p)
    (hcoord : (planeWord p a i).1 = (planeWord p a j).1) : i = j := by
  have hrem : i.val % p = j.val % p := by
    change ((i.val % p : ℕ) : ZMod p) = ((j.val % p : ℕ) : ZMod p) at hcoord
    have hv := congrArg ZMod.val hcoord
    rwa [ZMod.val_natCast_of_lt (Nat.mod_lt i.val hp),
      ZMod.val_natCast_of_lt (Nat.mod_lt j.val hp)] at hv
  apply Fin.ext
  rw [← Nat.mod_add_div i.val p, ← Nat.mod_add_div j.val p, hkey, hrem]

theorem planeWord_injective {p : ℕ} (hp : 0 < p) (a : ZMod p × ZMod p) :
    Function.Injective (planeWord p a) := by
  intro i j hij
  refine planeWord_pos_eq hp a ?_ (congrArg Prod.fst hij)
  simpa only [planeWord_key_val hp] using congrArg (fun w => (planeKey a.1 w).val) hij

private theorem mod_eq_distinct_less_than_twice {p x y z : ℕ}
    (hxy : x < y) (hyz : y < z) (hz : z < 2 * p)
    (hmxy : x % p = y % p) (hmyz : y % p = z % p) : False := by
  by_cases h : y < p
  · rw [Nat.mod_eq_of_lt (hxy.trans h), Nat.mod_eq_of_lt h] at hmxy
    omega
  · have hy : p ≤ y := by omega
    have hzy : p ≤ z := by omega
    have hymod : y % p = y - p := by
      rw [Nat.mod_eq_sub_mod hy, Nat.mod_eq_of_lt (by omega)]
    have hzmod : z % p = z - p := by
      rw [Nat.mod_eq_sub_mod hzy, Nat.mod_eq_of_lt (by omega)]
    omega

theorem orderedPlaneSubsequenceBound (p : ℕ) (hp : p.Prime) (hpOdd : 2 < p)
    (a b : ZMod p × ZMod p) (hab : a ≠ b) (r : ℕ)
    (h : CommonSubsequence (planeWord p a) (planeWord p b) r) : r ≤ 2 := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hpPos : 0 < p := (by decide : 0 < 2).trans hpOdd
  by_contra! hr
  rcases h with ⟨i, j, hi, hj, hmatch⟩
  let q₀ : Fin r := ⟨0, by omega⟩
  let q₁ : Fin r := ⟨1, by omega⟩
  let q₂ : Fin r := ⟨2, by omega⟩
  let P (q : Fin r) := planeWord p a (i q)
  have hA (q : Fin r) : a.1 ^ 2 * (P q).1 + a.1 * (P q).2.1 + (P q).2.2 = a.2 :=
    planeWord_equation a (i q)
  have hB (q : Fin r) : b.1 ^ 2 * (P q).1 + b.1 * (P q).2.1 + (P q).2.2 = b.2 := by
    dsimp [P]
    rw [hmatch q]
    exact planeWord_equation b (j q)
  have ht : a.1 ≠ b.1 := by
    intro ht
    exact hab (Prod.ext ht ((hA q₀).symm.trans (by simpa [ht] using hB q₀)))
  let d := (a.2 - b.2) / (a.1 - b.1)
  have hLine (q : Fin r) : (a.1 + b.1) * (P q).1 + (P q).2.1 = d := by
    apply (eq_div_iff (sub_ne_zero.mpr ht)).2
    linear_combination hA q - hB q
  have hkeyA (q : Fin r) : (planeKey a.1 (P q)).val = (i q).val / p :=
    planeWord_key_val hpPos a (i q)
  have hkeyB (q : Fin r) : (planeKey b.1 (P q)).val = (j q).val / p := by
    dsimp [P]
    rw [hmatch q]
    exact planeWord_key_val hpPos b (j q)
  have hStrict : StrictMono (fun q => (planeKey a.1 (P q)).val) := by
    intro x y hxy
    apply lt_of_le_of_ne
    · simpa only [hkeyA] using (Nat.div_le_div_right (show (i x).val ≤ (i y).val from (hi hxy).le))
    · intro hkeys
      have hK := ZMod.val_injective p hkeys
      have hc : (a.1 - b.1) * ((P x).1 - (P y).1) = 0 := by
        unfold planeKey at hK
        linear_combination hK - hLine x + hLine y
      have hx := sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left (sub_ne_zero.mpr ht))
      exact (ne_of_lt (hi hxy)) (planeWord_pos_eq hpPos a (by simpa only [hkeyA] using hkeys) hx)
  have hMono : Monotone (fun q => (planeKey b.1 (P q)).val) := by
    intro x y hxy
    simpa only [hkeyB] using (Nat.div_le_div_right (show (j x).val ≤ (j y).val from hj.monotone hxy))
  let s (q : Fin r) := (planeKey a.1 (P q)).val + (planeKey b.1 (P q)).val
  have hsumStrict : StrictMono s := by
    intro x y hxy
    exact Nat.add_lt_add_of_lt_of_le (hStrict hxy) (hMono hxy.le)
  have hsumLt (q : Fin r) : s q < 2 * p := by
    have ha := ZMod.val_lt (planeKey a.1 (P q))
    have hb := ZMod.val_lt (planeKey b.1 (P q))
    dsimp [s]
    omega
  have hsumCast (q : Fin r) : (s q : ZMod p) = 2 * d := by
    simp only [s, Nat.cast_add, ZMod.natCast_zmod_val, planeKey]
    linear_combination 2 * hLine q
  have hsumMod (q q' : Fin r) : s q % p = s q' % p := by
    have he := congrArg ZMod.val ((hsumCast q).trans (hsumCast q').symm)
    simpa only [ZMod.val_natCast] using he
  exact mod_eq_distinct_less_than_twice
    (hsumStrict (show q₀ < q₁ from show (0 : ℕ) < 1 by decide))
    (hsumStrict (show q₁ < q₂ from show (1 : ℕ) < 2 by decide))
    (hsumLt q₂) (hsumMod q₀ q₁) (hsumMod q₁ q₂)

end BorelGraphMission

open BorelGraphMission

theorem solution (p : ℕ) (hp : p.Prime) (hpOdd : 2 < p)
    (a b : ZMod p × ZMod p) (hab : a ≠ b) (r : ℕ)
    (h : CommonSubsequence (planeWord p a) (planeWord p b) r) : r ≤ 2 :=
  orderedPlaneSubsequenceBound p hp hpOdd a b hab r h
