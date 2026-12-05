-- Prove2me | solution 1 for Nonadditivity.SMFiniteBin.spectral_defect_bounds
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:24:12.799663+00:00
-- url     : https://prove2.me/submissions/ef4f0d13-0608-448c-974f-c24945132e38

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_8e.hex_cc.Def_CapacityGap_SMFiniteBin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Theorems.hex_e7.hex_b9.Thm_Nonadditivity_Affinity_jensen_affinity
import Theorems.hex_b8.hex_c9.Thm_Nonadditivity_Affinity_kernel_orthogonality_of_le
import Theorems.hex_8b.hex_a1.Thm_Nonadditivity_Affinity_positive_half_collision
import Theorems.hex_d4.hex_44.Thm_Nonadditivity_Affinity_positive_half_jensen
import Theorems.hex_7f.hex_b2.Thm_Nonadditivity_SMBinWidth_spectral_defect

/-! Umegaki affinity and arbitrary binary acceptance effects in finite dimension. -/
noncomputable section
namespace Nonadditivity.Affinity
open Entropy
open scoped Matrix ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator
open WithLp

variable {d : Type*} [Fintype d] [DecidableEq d]










theorem spectral_weights (a : DensityMatrix d) : spectral (basis a) a.weights = a.matrix :=
  a.positive.isHermitian.spectral_theorem.symm

theorem spectral_psd (U : unitary (Mat d)) (f : d → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (spectral U f).PosSemidef := by
  unfold spectral
  rw [Unitary.conjStarAlgAut_apply]
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  apply Matrix.PosSemidef.diagonal
  intro i
  change (0:ℂ) ≤ (f i : ℂ)
  exact_mod_cast hf i

theorem root_psd (a : DensityMatrix d) : (root a).PosSemidef :=
  spectral_psd _ _ (fun _ => Real.sqrt_nonneg _)

theorem root_sq (a : DensityMatrix d) : root a * root a = a.matrix := by
  unfold root spectral
  rw [← map_mul, Matrix.diagonal_mul_diagonal, ← spectral_weights a]
  apply congrArg (Unitary.conjStarAlgAut ℂ _ _)
  congr 1
  funext i
  simp [← Complex.ofReal_mul, Real.mul_self_sqrt (a.weights_nonneg i)]
















































end Nonadditivity.Affinity

end

/-! The finite stationary tilt in bits and the collision range on the original mask. -/

noncomputable section
namespace Nonadditivity.SMFiniteTilt

open Affinity Collision Entropy Finset
open scoped Matrix MatrixOrder ComplexOrder





/-- The normalized square-root overlap of two density matrices is at most one. -/
private theorem root_overlap_le_one {d : Type*} [Fintype d] [DecidableEq d]
    (a b : DensityMatrix d) : (root a * root b).trace.re ≤ 1 := by
  let X := root a - root b
  have herm : Xᴴ = X := by dsimp [X]; simp only [Matrix.conjTranspose_sub,
    (root_psd a).isHermitian.eq,(root_psd b).isHermitian.eq]
  have pos := (RCLike.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self X).trace_nonneg).1
  change 0 ≤ (Xᴴ * X).trace.re at pos
  rw [herm] at pos
  dsimp only [X] at pos
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re,
    root_sq, a.normalized, b.normalized, Complex.one_re, Matrix.trace_mul_comm (root b) (root a)] at pos
  linarith only [pos]

/-- Nonnegativity of the order-two divergence for supported density matrices,
including singular references. The formal collision uses a pseudoinverse on support. -/
theorem one_le_collision {d : Type*} [Fintype d] [DecidableEq d] (a b : DensityMatrix d)
    {K : ℝ} (dom : a.matrix ≤ K • b.matrix) : 1 ≤ collision a b := by
  have jensen := jensen_affinity a b (kernel_orthogonality_of_le a b dom)
  have entropy := Real.exp_le_one_iff.mp (jensen.trans (root_overlap_le_one a b))
  have lower := (Real.one_le_exp (by linarith : 0 ≤ relativeEntropy a b / 2)).trans
    ((positive_half_jensen a b).trans (positive_half_collision a b dom))
  by_contra! contra
  rcases le_total (collision a b) 0 with z | positive
  · rw [Real.sqrt_eq_zero_of_nonpos z] at lower
    linarith only [lower]
  · nlinarith only [Real.sq_sqrt positive,lower,contra, sq_nonneg (Real.sqrt (collision a b)-1)]







end Nonadditivity.SMFiniteTilt

end

/-! Finite single-coordinate tests on the original mask, in bits. -/

open Nonadditivity
open Nonadditivity.SMFiniteBin
open Affinity Entropy Channels SMBinWidth
open scoped Matrix ComplexOrder MatrixOrder
variable {d : Type*} [Fintype d] [DecidableEq d]

theorem solution (a b : DensityMatrix d) {K M : ℝ} (hK : 0 < K)
    (dom : a.matrix ≤ M • b.matrix) :
    let Δ := ∑ j, pairMass a b j * defect (mismatch a b K j)
    let x := collision a b / K
    let D := relativeEntropy a b / Real.log 2
    let v := Real.log 2 * (D - Real.logb 2 K)
    0 ≤ Δ ∧ Δ ≤ Real.sqrt x - 1 - v/2 ∧
      Real.sqrt x - 1 - v/2 ≤ (x-1-v)/2 := by
  intro Δ x D v
  have value : v = relativeEntropy a b - Real.log K := by
    dsimp only [v, D, Real.logb]
    field_simp
  have nonnegative : 0 ≤ collision a b := zero_le_one.trans (SMFiniteTilt.one_le_collision a b dom)
  have root : Real.exp (-Real.log K/2)*Real.sqrt (collision a b) = Real.sqrt x := by
    have rootK : Real.sqrt K = Real.exp (Real.log K/2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hK, mul_one_div]
    dsimp only [x]
    rw [show -Real.log K/2 = -(Real.log K/2) by ring, Real.exp_neg,
      ←rootK, Real.sqrt_div nonnegative, inv_mul_eq_div]
  refine ⟨Finset.sum_nonneg ?_, ?_, ?_⟩
  · intro j _
    apply mul_nonneg (mul_nonneg (a.weights_nonneg _) (Complex.normSq_nonneg _))
    unfold defect
    linarith only [Real.add_one_le_exp (Real.log 2 * mismatch a b K j / 2)]
  · simpa only [Δ, root, value] using SMBinWidth.spectral_defect a b K dom
  · nlinarith only [sq_nonneg (Real.sqrt x-1),Real.sq_sqrt (div_nonneg nonnegative hK.le)]
