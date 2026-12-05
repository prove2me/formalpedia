-- Prove2me | solution 1 for Nonadditivity.BellReadout.manuscript_readout_bound
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:08:42.511794+00:00
-- url     : https://prove2.me/submissions/821a9266-ffba-4b3a-a4ee-c96549a14fcf

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Theorems.hex_72.hex_d4.Thm_Nonadditivity_BellReadout_holevo_ge_flagged_additive
import Theorems.hex_d5.hex_a4.Thm_Nonadditivity_Bell_flaggedRate

/-! Classical part of the Bell calculation. The conditional noise is uniform
on a product of lists. The statements cover every choice of the reported lists. -/
namespace Nonadditivity.Bell

open Finset







theorem entropy_uniform {G : Type*} [Fintype G] [DecidableEq G]
    (S : Finset G) (hS : S.Nonempty) : entropy (uniformOn S) = Real.log S.card := by
  classical
  have hn : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  unfold entropy uniformOn
  simp only [apply_ite Real.log, ite_mul, mul_ite, mul_zero, zero_mul,
    Real.log_inv, Real.log_zero]
  simp [hn]









end Nonadditivity.Bell

/-! # Holevo information of flagged additive Bell readouts

In a common readout basis, the flag and displaced Bell label form a classical
pair. The proof takes the entropy of the actual output density matrices and
constructs the uniform input ensemble in the supremum defining Holevo information.
All logarithms in this module are natural. -/

noncomputable section

open scoped Matrix BigOperators Kronecker

namespace Nonadditivity.BellReadout

open Entropy Channels StateEnsembles











variable {G F d K : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
  [Fintype F] [DecidableEq F] [Nonempty F] [Fintype d] [DecidableEq d] [Fintype K]



section DisplacementNoise

variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [AddCommGroup A]







end DisplacementNoise


section Masks

variable {m p h : ℕ} [NeZero p]





private theorem maskMass_sum (retention : ℝ) : ∑ b : Fin m → Bool, maskMass retention b = 1 := by
  unfold maskMass
  rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => if b then retention else 1 - retention)]
  simp



end Masks

end Nonadditivity.BellReadout

end

/-! # Holevo information of flagged additive Bell readouts

In a common readout basis, the flag and displaced Bell label form a classical
pair. The proof takes the entropy of the actual output density matrices and
constructs the uniform input ensemble in the supremum defining Holevo information.
All logarithms in this module are natural. -/



open scoped Matrix BigOperators Kronecker

open Nonadditivity
open Nonadditivity.BellReadout

open Entropy Channels StateEnsembles











variable {G F d K : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
  [Fintype F] [DecidableEq F] [Nonempty F] [Fintype d] [DecidableEq d] [Fintype K]



section DisplacementNoise

variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [AddCommGroup A]







end DisplacementNoise




variable {m p h : ℕ} [NeZero p]

theorem solution {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (T : KrausChannel d (((Fin m → Bool) × S) × (Fin m → ZMod p)) K)
    (input : (Fin m → ZMod p) → DensityMatrix d)
    (U : unitary (Matrix (((Fin m → Bool) × S) × (Fin m → ZMod p))
      (((Fin m → Bool) × S) × (Fin m → ZMod p)) ℂ))
    (retention : ℝ) (pr : S → ℝ) (hpr : ∑ s, pr s = 1)
    (H : S → Fin m → Finset (ZMod p)) (hh : 0 < h) (hH : ∀ s i, (H s i).card = h)
    (hout : ∀ a, (T.output (input a)).matrix = (U : Matrix _ _ ℂ) *
      Matrix.diagonal (fun x : ((Fin m → Bool) × S) × (Fin m → ZMod p) =>
      ((maskMass retention x.1.1 * pr x.1.2 *
        Bell.uniformOn (noiseSupport (H x.1.2) x.1.1) (x.2-a) : ℝ) : ℂ)) *
      (star U : Matrix _ _ ℂ)) :
    (m : ℝ) * retention * Real.log ((p : ℝ)/h) ≤ T.holevo := by
  classical
  let q := fun x : (Fin m → Bool) × S => maskMass retention x.1 * pr x.2
  let law := fun x : (Fin m → Bool) × S => Bell.uniformOn (noiseSupport (H x.2) x.1)
  have hq : ∑ x, q x = 1 := by
    simp only [q, Fintype.sum_prod_type, ← Finset.mul_sum, hpr, mul_one, maskMass_sum]
  have hsupport (x : (Fin m → Bool) × S) : (noiseSupport (H x.2) x.1).Nonempty := by
    apply Fintype.piFinset_nonempty.mpr
    intro i
    split
    · exact Finset.card_pos.mp ((hH _ _).symm ▸ hh)
    · exact Finset.univ_nonempty
  have hlaw (x) : ∑ y, law x y = 1 := Bell.uniform_sums_one _ (hsupport x)
  have hb := holevo_ge_flagged_additive T input U q law hq hlaw hout
  have hcard : (Fintype.card (Fin m → ZMod p) : ℝ) = (p : ℝ)^m := by simp
  have he (x) : shannon (law x) = Real.log ((noiseSupport (H x.2) x.1).card : ℝ) :=
    Bell.entropy_uniform _ (hsupport x)
  rw [hcard] at hb
  apply le_trans (le_of_eq ?_) hb
  calc
    (m : ℝ) * retention * Real.log ((p : ℝ)/h) =
        ∑ s, pr s * ((m : ℝ) * retention * Real.log ((p : ℝ)/h)) := by
      rw [← Finset.sum_mul, hpr, one_mul]
    _ = ∑ s, pr s * ∑ b, maskMass retention b *
          (Real.log ((p : ℝ)^m) - shannon (law (b,s))) := by
      apply Finset.sum_congr rfl
      intro s _
      simp_rw [he]
      rw [← Bell.flaggedRate hh retention (H s) (hH s)]
      rfl
    _ = ∑ x, q x * (Real.log ((p : ℝ)^m) - shannon (law x)) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp only [q, Finset.mul_sum, mul_left_comm, mul_assoc]
    _ = _ := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq, one_mul]
