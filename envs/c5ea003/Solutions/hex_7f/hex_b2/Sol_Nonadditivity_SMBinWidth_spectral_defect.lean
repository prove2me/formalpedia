-- Prove2me | solution 1 for Nonadditivity.SMBinWidth.spectral_defect
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:23:29.442737+00:00
-- url     : https://prove2.me/submissions/5e050c2f-aaa0-4c9e-9a38-20dbf25c97a4

import Definitions.hex_a8.hex_05.Def_CapacityGap_SMBinWidth
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.ExponentialBounds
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
import Theorems.hex_8b.hex_a1.Thm_Nonadditivity_Affinity_positive_half_collision
import Theorems.hex_4d.hex_8c.Thm_Nonadditivity_Affinity_relativeEntropy_pairs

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

/-! Explicit spectral-bin width in bits for the single-coordinate test of SM Lemma S9. -/
noncomputable section
namespace Nonadditivity.SMBinWidth













open Affinity Entropy
open scoped MatrixOrder ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d]



private theorem pairMass_sum (a b : DensityMatrix d) : ∑ r, pairMass a b r = 1 := by
  simp only [Fintype.sum_prod_type, pairMass, ← Finset.mul_sum, mix_row, mul_one, a.weights_sum]







end Nonadditivity.SMBinWidth

end

/-! Explicit spectral-bin width in bits for the single-coordinate test of SM Lemma S9. -/

open Nonadditivity
open Nonadditivity.SMBinWidth













open Affinity Entropy
open scoped MatrixOrder ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem solution (a b : DensityMatrix d) (K : ℝ) {M : ℝ} (hd : a.matrix ≤ M • b.matrix) :
    ∑ r, pairMass a b r * defect (mismatch a b K r) ≤
      Real.exp (-Real.log K/2) * Real.sqrt (collision a b) - 1 -
        (relativeEntropy a b - Real.log K)/2 := by
  let F := Real.exp (-Real.log K/2)
  let v (r : d × d) := Real.log (a.weights r.1) - Real.log (b.weights r.2)
  have term (r : d × d) : pairMass a b r * defect (mismatch a b K r) =
      F*(pairMass a b r * Real.exp (v r/2)) - pairMass a b r -
      (pairMass a b r*v r - pairMass a b r*Real.log K)/2 := by
    have shift : Real.log 2 * mismatch a b K r / 2 = -Real.log K/2 + v r/2 := by
      unfold mismatch v
      field_simp [ne_of_gt (Real.log_pos (by norm_num : (1:ℝ) < 2))]
      ring
    rw [defect, shift, Real.exp_add]
    dsimp [F]
    ring
  simp_rw [term]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, pairMass_sum,
    ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, pairMass_sum, one_mul]
  have he : ∑ r, pairMass a b r * Real.exp (v r/2) = halfMoment a b := by rw [Fintype.sum_prod_type]; rfl
  have hv : ∑ r, pairMass a b r * v r = relativeEntropy a b := by
    rw [Fintype.sum_prod_type, relativeEntropy_pairs]; rfl
  rw [he,hv]
  have := mul_le_mul_of_nonneg_left (positive_half_collision a b hd) (Real.exp_pos (-Real.log K/2)).le
  dsimp [F]
  linarith
