-- Prove2me | solution 1 for Nonadditivity.Affinity.positive_half_collision
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T01:34:01.357241+00:00
-- url     : https://prove2.me/submissions/162f3944-cea5-4a96-b407-6754e8d3a076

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
import Theorems.hex_b8.hex_c9.Thm_Nonadditivity_Affinity_kernel_orthogonality_of_le
import Theorems.hex_46.hex_36.Thm_Nonadditivity_Affinity_spectral_pair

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















omit [DecidableEq d] in
private theorem vec_pair (A B : Mat d) : ⟪Nonadditivity.Affinity.vec A,Nonadditivity.Affinity.vec B⟫_ℂ = (Aᴴ * B).trace := by
  unfold Nonadditivity.Affinity.vec
  rw [EuclideanSpace.inner_toLp_toLp, ← Flagged.bell_overlap]
  simp [dotProduct, mul_comm]

omit [DecidableEq d] in
private theorem vec_sq (A : Mat d) : ‖Nonadditivity.Affinity.vec A‖^2 = (Aᴴ * A).trace.re := by
  rw [@norm_sq_eq_re_inner ℂ, vec_pair]
  rfl

omit [DecidableEq d] in
private theorem cs (A B : Mat d) : (Aᴴ * B).trace.re ≤ ‖Nonadditivity.Affinity.vec A‖ * ‖Nonadditivity.Affinity.vec B‖ := by
  rw [← vec_pair]
  exact re_inner_le_norm (𝕜 := ℂ) (Nonadditivity.Affinity.vec A) (Nonadditivity.Affinity.vec B)




























end Nonadditivity.Affinity

end

/-! Umegaki affinity and arbitrary binary acceptance effects in finite dimension. -/

open Nonadditivity
open Nonadditivity.Affinity
open Entropy
open scoped Matrix ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator
open WithLp

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem solution (a b : DensityMatrix d) {K : ℝ} (hd : a.matrix ≤ K • b.matrix) :
    halfMoment a b ≤ Real.sqrt (collision a b) := by
  let X := root a
  let Z := invRoot b
  let B := X*Z*X
  have hX : Xᴴ = X := (root_psd a).isHermitian.eq
  have hZ : Zᴴ = Z := (spectral_psd (basis b) _ (fun j => inv_nonneg.mpr (Real.sqrt_nonneg (b.weights j)))).isHermitian.eq
  have hB : Bᴴ = B := by simp [B, hX, hZ, Matrix.mul_assoc]
  have hnX : ‖Nonadditivity.Affinity.vec X‖=1 := by
    have h := vec_sq X
    rw [hX, show X*X = a.matrix from root_sq a, a.normalized, Complex.one_re] at h
    nlinarith only [h, norm_nonneg (Nonadditivity.Affinity.vec X)]
  have hnB : ‖Nonadditivity.Affinity.vec B‖ = Real.sqrt (collision a b) := by
    rw [← Real.sqrt_sq (norm_nonneg (Nonadditivity.Affinity.vec B)), vec_sq, hB]
    rfl
  have hc := cs X B
  rw [hX, hnX, hnB, one_mul] at hc
  apply le_trans (le_of_eq _) hc
  let g (k : d) := a.weights k * Real.sqrt (a.weights k)
  have hprod : spectral (basis a) g = a.matrix * X := by
    conv_rhs => rw [← spectral_weights a]
    unfold X root spectral
    rw [← map_mul, Matrix.diagonal_mul_diagonal]
    congr 2
    funext k
    simp [g]
  have htr : (X*B).trace = ((a.matrix * X) * Z).trace := by
    rw [show X*B = (X*X*Z)*X by dsimp [B]; noncomm_ring, Matrix.trace_mul_comm _ X]
    rw [← root_sq a]
    change (X*(X*X*Z)).trace = (X*X*X*Z).trace
    simp only [Matrix.mul_assoc]
  rw [htr, ← hprod]
  change halfMoment a b = (spectral (basis a) g * spectral (basis b) _).trace.re
  rw [spectral_pair]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change a.weights i * mix (basis a) (basis b) i j *
    Real.exp ((Real.log (a.weights i) - Real.log (b.weights j))/2) =
      (a.weights i * Real.sqrt (a.weights i)) * (Real.sqrt (b.weights j))⁻¹ * _
  by_cases ha : a.weights i = 0
  · simp [ha]
  have hap := lt_of_le_of_ne (a.weights_nonneg i) (Ne.symm ha)
  by_cases hb : b.weights j = 0
  · simp [kernel_orthogonality_of_le a b hd i j hap hb]
  have hbp := lt_of_le_of_ne (b.weights_nonneg j) (Ne.symm hb)
  rw [Real.exp_half, Real.exp_sub, Real.exp_log hap, Real.exp_log hbp,
    Real.sqrt_div (a.weights_nonneg _), div_eq_mul_inv]
  ring
