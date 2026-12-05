-- Prove2me | solution 1 for Nonadditivity.Affinity.jensen_affinity
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T01:27:47.933908+00:00
-- url     : https://prove2.me/submissions/f47e0e6d-12fa-4b8c-ae2a-1f9df69e5108

import Definitions.hex_53.hex_f0.Def_CapacityGap_Affinity
import Definitions.hex_e7.hex_ca.Def_CapacityGap_Flagged
import Definitions.hex_d5.hex_51.Def_Nonadditivity_ChannelExtensions
import Definitions.hex_91.hex_f2.Def_Nonadditivity_Channels
import Definitions.hex_e8.hex_a2.Def_Nonadditivity_Entropy
import Definitions.hex_a5.hex_20.Def_Nonadditivity_StateEnsembles
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Theorems.hex_4d.hex_8c.Thm_Nonadditivity_Affinity_relativeEntropy_pairs
import Theorems.hex_46.hex_36.Thm_Nonadditivity_Affinity_spectral_pair

/-! Umegaki affinity and arbitrary binary acceptance effects in finite dimension. -/
noncomputable section
namespace Nonadditivity.Affinity
open Entropy
open scoped Matrix ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator
open WithLp

variable {d : Type*} [Fintype d] [DecidableEq d]




















theorem mix_row (U V : unitary (Mat d)) (i : d) : ∑ j, mix U V i j = 1 := by
  let B := star U * V
  have h := congrArg (fun A : Mat d => A i i) (Unitary.coe_mul_star_self B)
  simp only [Unitary.coe_star, Matrix.mul_apply, Matrix.star_apply, Complex.star_def, Complex.mul_conj, Matrix.one_apply_eq] at h
  unfold mix
  change (∑ j, Complex.normSq ((B : Mat d) i j)) = 1
  exact_mod_cast h












































end Nonadditivity.Affinity

end

/-! Umegaki affinity and arbitrary binary acceptance effects in finite dimension. -/

open Nonadditivity
open Nonadditivity.Affinity
open Entropy
open scoped Matrix ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator
open WithLp

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem solution (a b : DensityMatrix d)
    (hsupp : ∀ i j, 0 < a.weights i → b.weights j = 0 → mix (basis a) (basis b) i j = 0) :
    Real.exp (-(relativeEntropy a b)/2) ≤ (root a * root b).trace.re := by
  let μ (t : d × d) := a.weights t.1 * mix (basis a) (basis b) t.1 t.2
  let L (t : d × d) := (Real.log (b.weights t.2) - Real.log (a.weights t.1))/2
  have hμ : (∑ t, μ t) = 1 := by
    simp only [Fintype.sum_prod_type, μ, ← Finset.mul_sum, mix_row, mul_one, a.weights_sum]
  have hmean : (∑ t, μ t * L t) = -relativeEntropy a b / 2 := by
    rw [relativeEntropy_pairs, Fintype.sum_prod_type]
    simp only [← Finset.sum_neg_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp [μ, L]
    ring
  have hexp := convexOn_exp.map_sum_le (t := Finset.univ) (p := L)
    (w := μ) (fun t _ => mul_nonneg (a.weights_nonneg _) (Complex.normSq_nonneg _)) hμ
    (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul, hmean] at hexp
  apply hexp.trans_eq
  rw [root, root, spectral_pair, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change (a.weights i * mix (basis a) (basis b) i j) *
    Real.exp ((Real.log (b.weights j) - Real.log (a.weights i))/2) = _
  by_cases ha : a.weights i = 0
  · simp [ha]
  have hap := lt_of_le_of_ne (a.weights_nonneg i) (Ne.symm ha)
  by_cases hb : b.weights j = 0
  · simp [hsupp i j hap hb]
  have hbp := lt_of_le_of_ne (b.weights_nonneg j) (Ne.symm hb)
  rw [Real.exp_half, Real.exp_sub, Real.exp_log hbp, Real.exp_log hap,
    Real.sqrt_div (b.weights_nonneg _)]
  field_simp [(Real.sqrt_pos.2 hap).ne']
  rw [← Real.sq_sqrt (a.weights_nonneg i)]
  simp only [Real.sqrt_sq (Real.sqrt_nonneg _)]
  ring
