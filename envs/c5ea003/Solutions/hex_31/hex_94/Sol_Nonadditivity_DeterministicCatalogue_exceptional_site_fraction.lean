-- Prove2me | solution 1 for Nonadditivity.DeterministicCatalogue.exceptional_site_fraction
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:15:10.790643+00:00
-- url     : https://prove2.me/submissions/c6ccda2c-a3ff-4c5e-a79e-772e32c8ad2d

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Real.Sqrt
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic
import Theorems.hex_44.hex_f7.Thm_Nonadditivity_DeterministicCatalogue_exceptional_sites

/-! Placement of complete catalogues in the ambient alternating matrix.
The half-dimension `H` is used so that the padding consists of complete pairs. -/
namespace Nonadditivity.DeterministicCatalogue

open Matrix





theorem width_fits (p H : ℕ) : period p (halfWidth p H) ≤ (2*H).sqrt :=
  Nat.findGreatest_spec (P := fun h => period p h ≤ (2*H).sqrt) (m := 0) (Nat.zero_le _) (by simp [period])

theorem count_lower (p : ℕ) (hp : 3 ≤ p) (h : ℕ) : 2^h ≤ count p h := by
  induction h with
  | zero => simp [count]
  | succ h ih =>
    have hp' : p ≤ p^(2*h+1) := le_self_pow₀ (by omega) (by omega)
    have hpow : 1 ≤ p^(2*h) := Nat.one_le_pow _ _ (by omega)
    have hmul := Nat.mul_le_mul ih hpow
    rw [Nat.mul_one] at hmul
    exact (pow_succ 2 h).le.trans (Nat.mul_le_mul hmul (by omega))











theorem padding_lt {p H : ℕ} (h : 0 < halfWidth p H * count p (halfWidth p H)) :
    2 * paddingPairs p H < period p (halfWidth p H) := by
  have he := Nat.mod_lt H h
  unfold paddingPairs period
  nlinarith







variable (p : ℕ) [Fact p.Prime]






























end Nonadditivity.DeterministicCatalogue

/-! Exact counts in the same finite sets of upper entries as the probability bounds. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue

open Finset
open scoped Classical

variable (p : ℕ) [Fact p.Prime]









theorem count_eq_card (h : ℕ) : count p h = (nonsingular p (2*h)).card := by
  simpa using Fintype.card_congr (rankEquiv p h)


















private theorem weight_fraction (w bad total tail bound m : ℕ) {δ : ℝ}
    (hN : 0 < (total : ℝ)) (hm : 0 < (m : ℝ)) (fit : w*total ≤ m)
    (pad : tail ≤ bound) (hz : (bad : ℝ) / total ≤ δ) :
    ((w*bad+tail : ℕ) : ℝ)/m ≤ δ + (bound : ℝ)/m := by
  have hb := (div_le_iff₀ hN).mp hz
  have hδ : 0 ≤ δ := (div_nonneg (Nat.cast_nonneg bad) hN.le).trans hz
  have hw : (w : ℝ)*total ≤ m := by exact_mod_cast fit
  have ht : (tail : ℝ) ≤ bound := by exact_mod_cast pad
  rw [div_le_iff₀ hm, add_mul, div_mul_cancel₀ _ hm.ne']
  push_cast
  linarith only [ht, mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg w),
    mul_le_mul_of_nonneg_left hw hδ]



end Nonadditivity.DeterministicCatalogue

end

/-! Exact counts in the same finite sets of upper entries as the probability bounds. -/

open Nonadditivity
open Nonadditivity.DeterministicCatalogue

open Finset
open scoped Classical

variable (p : ℕ) [Fact p.Prime]

theorem solution (H : ℕ) (hp : 3 ≤ p) (hh : 0 < halfWidth p H)
    (P : (RandomForm.UpperPairs (Fin (2*halfWidth p H)) → ZMod p) → Prop) {δ : ℝ}
    (hδ : ((((nonsingular p (2*halfWidth p H)).filter (fun J => ¬P J)).card : ℕ) : ℝ) /
      (nonsingular p (2*halfWidth p H)).card ≤ δ) :
    (((univ.filter (fun i => ¬sitePasses p H P i)).card : ℝ) / (2*H : ℕ)) ≤
      δ + ((2*H).sqrt : ℝ) / (2*H : ℕ) := by
  let h := halfWidth p H
  let N := nonsingular p (2*h)
  let B := (N.filter (fun J => ¬P J)).card
  have hc : 0 < count p h := (pow_pos (by decide : 0 < 2) _).trans_le (count_lower p hp h)
  have hw := width_fits p H
  have hpad := (padding_lt (show 0 < halfWidth p H * count p (halfWidth p H) from
    Nat.mul_pos hh hc)).le.trans hw
  have hN : 0 < (N.card : ℝ) := by exact_mod_cast (count_eq_card p h ▸ hc)
  have hH : 0 < 2*H := by
    by_contra! hz
    have h0 : (2*H).sqrt = 0 := by simp [show 2*H=0 by omega]
    rw [h0] at hw
    have hper : 0 < period p (halfWidth p H) := Nat.mul_pos (by omega) hc
    omega
  have hH' : 0 < ((2*H : ℕ) : ℝ) := by exact_mod_cast hH
  have hsize : (2*h)*copies p H*N.card ≤ 2*H := by
    rw [show N.card = count p h from (count_eq_card p h).symm]
    have he := size p H
    dsimp [h]
    calc
      _ = copies p H*count p (halfWidth p H)*(2*halfWidth p H) := by ring
      _ ≤ _ := he ▸ Nat.le_add_right _ _
  rw [exceptional_sites]
  exact weight_fraction _ B N.card _ _ _ hN hH' hsize hpad hδ
