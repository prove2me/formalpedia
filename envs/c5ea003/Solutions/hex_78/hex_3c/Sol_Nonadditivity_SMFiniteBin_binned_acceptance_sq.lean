-- Prove2me | solution 1 for Nonadditivity.SMFiniteBin.binned_acceptance_sq
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:23:44.096253+00:00
-- url     : https://prove2.me/submissions/dcc7f58b-7428-486a-b484-6f72864a9bb3

import Definitions.hex_84.hex_95.Def_Nonadditivity_AdjointPurity
import Definitions.hex_47.hex_25.Def_CapacityGap_MaskWindow
import Definitions.hex_a8.hex_05.Def_CapacityGap_SMBinWidth
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Theorems.hex_46.hex_36.Thm_Nonadditivity_Affinity_spectral_pair

namespace Nonadditivity.FineWindow
end Nonadditivity.FineWindow

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/








/-!
# Concrete state expectations and the adjoint-to-purity bridge

The norm on matrices in this file is the Euclidean operator norm. The
Hilbert--Schmidt length is defined by the actual matrix trace, independently
of the operator norm instance. The state expectation bound is proved from
positive semidefiniteness and trace normalization.
-/

noncomputable section

namespace Nonadditivity.AdjointPurity

open Nonadditivity.Entropy
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]



































end Nonadditivity.AdjointPurity

end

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




















































end Nonadditivity.Affinity

end

/-! Spectral window tests from the pair law of finite, possibly singular density matrices. -/
noncomputable section
namespace Nonadditivity.Affinity
open Entropy
open scoped Matrix ComplexOrder MatrixOrder
variable {d : Type*} [Fintype d] [DecidableEq d]
variable {L : Type*} [Fintype L] [DecidableEq L]





private theorem m_spectral (U : unitary (Mat d)) (f g : d → ℝ) :
    spectral U f * spectral U g = spectral U (fun i => f i * g i) := by
  simp only [spectral, ← map_mul, Matrix.diagonal_mul_diagonal, Complex.ofReal_mul]



private theorem mono_spectral (U : unitary (Mat d)) {f g : d → ℝ} (h : ∀ i, f i ≤ g i) :
    spectral U f ≤ spectral U g := by
  have hn := (spectral_psd U (fun i => g i-f i) (fun i => sub_nonneg.mpr (h i))).nonneg
  apply sub_nonneg.mp
  convert hn using 1
  unfold spectral
  rw [← map_sub, Matrix.diagonal_sub]
  congr 2
  funext i
  simp

private theorem spec_one (U : unitary (Mat d)) : spectral U (fun _ => 1) = 1 := by
  simp [spectral]

omit [Fintype L] in
private theorem bit_nonneg (τ : ℝ → Option L) (l : L) (x : ℝ) : 0 ≤ Nonadditivity.Affinity.bit τ l x := by
  unfold Nonadditivity.Affinity.bit; split <;> norm_num

omit [Fintype L] in
theorem window_effect (a : DensityMatrix d) (τ : ℝ → Option L) (l : L) :
    0 ≤ window a τ l ∧ window a τ l ≤ 1 ∧ window a τ l * window a τ l = window a τ l := by
  refine ⟨(spectral_psd _ _ (fun i => bit_nonneg _ _ _)).nonneg, ?_, ?_⟩
  · rw [← spec_one (basis a)]
    apply mono_spectral
    intro i
    unfold Nonadditivity.Affinity.bit; split <;> norm_num
  · unfold window
    rw [m_spectral]
    congr 1
    funext i
    unfold Nonadditivity.Affinity.bit; split <;> norm_num

























open Channels





end Nonadditivity.Affinity

end

/-! Squared matched-bin probability and the resulting physical test effect. -/
noncomputable section
namespace Nonadditivity.SMFiniteBin
open Affinity Entropy Channels
open scoped Matrix ComplexOrder MatrixOrder
variable {d : Type*} [Fintype d] [DecidableEq d]
variable {L : Type*} [Fintype L] [DecidableEq L]

private theorem spectral_mul (U : unitary (Mat d)) (f g : d → ℝ) :
    spectral U f * spectral U g = spectral U (fun i => f i * g i) := by
  simp only [spectral, ← map_mul, Matrix.diagonal_mul_diagonal, Complex.ofReal_mul]

omit [Fintype L] in
private theorem disjoint_windows (a : DensityMatrix d) (τ : ℝ → Option L)
    {l j : L} (hl : l ≠ j) : window a τ l * window a τ j = 0 := by
  change spectral (basis a) (fun i => if τ (a.weights i) = some l then 1 else 0) *
    spectral (basis a) (fun i => if τ (a.weights i) = some j then 1 else 0) = 0
  rw [spectral_mul]
  have zero : (fun i => (if τ (a.weights i) = some l then (1:ℝ) else 0) *
      (if τ (a.weights i) = some j then 1 else 0)) = fun _ => 0 := by
    funext i
    split_ifs <;> simp_all
  rw [zero]
  simp [spectral]

private theorem trace_variance (a : DensityMatrix d) (X : Mat d) :
    (a.matrix*X).trace.re ^ 2 ≤ (a.matrix*(X*Xᴴ)).trace.re := by
  let v := (a.matrix*X).trace.re
  let Y := X - (v:ℂ) • (1 : Mat d)
  have nonneg := (RCLike.nonneg_iff.mp (AdjointPurity.trace_mul_nonneg a.positive
    (Matrix.posSemidef_self_mul_conjTranspose Y))).1
  have starReal : (a.matrix*Xᴴ).trace.re = v := by
    have h := congrArg (fun B : Mat d => B.trace.re) (show (a.matrix*X)ᴴ=Xᴴ*a.matrix by
      rw [Matrix.conjTranspose_mul, a.positive.isHermitian.eq])
    simpa only [Function.comp_apply,Matrix.trace_conjTranspose, Complex.star_def,
      Complex.conj_re, Matrix.trace_mul_comm Xᴴ a.matrix, v] using h.symm
  have id : a.matrix*(Y*Yᴴ) = a.matrix*(X*Xᴴ) - (v:ℂ) • (a.matrix*Xᴴ) -
      (v:ℂ) • (a.matrix*X) + (v:ℂ) • ((v:ℂ) • a.matrix) := by
    simp only [Y, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul, smul_sub]
    abel
  change 0 ≤ (a.matrix*(Y*Yᴴ)).trace.re at nonneg
  rw [id, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, a.normalized] at nonneg
  simp only [smul_eq_mul, Complex.add_re, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, mul_one,starReal] at nonneg
  dsimp only [v] at *
  linarith only [nonneg]



end Nonadditivity.SMFiniteBin

end

/-! Squared matched-bin probability and the resulting physical test effect. -/

open Nonadditivity
open Nonadditivity.SMFiniteBin
open Affinity Entropy Channels
open scoped Matrix ComplexOrder MatrixOrder
variable {d : Type*} [Fintype d] [DecidableEq d]
variable {L : Type*} [Fintype L] [DecidableEq L]

theorem solution (a b : DensityMatrix d) (τ υ : ℝ → Option L) :
    (agreedMass a b τ υ)^2 ≤ (a.matrix*binnedEffect a b τ υ).trace.re := by
  let P := window a τ
  let Q := window b υ
  let X := ∑ l, Q l*P l
  have self (z : DensityMatrix d) (s : ℝ → Option L) (l : L) :
      (window z s l)ᴴ = window z s l :=
    (Matrix.nonneg_iff_posSemidef.mp (window_effect z s l).1).isHermitian.eq
  have bin (l : L) : (a.matrix*(Q l*P l)).trace.re =
      ∑ i, ∑ j, (a.weights i * (if τ (a.weights i) = some l then 1 else 0)) *
        (if υ (b.weights j) = some l then 1 else 0) * mix (basis a) (basis b) i j := by
    rw [←Matrix.mul_assoc, Matrix.trace_mul_cycle]
    rw [←spectral_weights a]
    change (spectral (basis a) _ * spectral (basis a) _ * spectral (basis b) _).trace.re = _
    rw [spectral_mul, spectral_pair]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change ((if τ (a.weights i) = some l then (1:ℝ) else 0) * a.weights i) * _ * _ = _
    rw [mul_comm _ (a.weights i)]
    rfl
  have traceX : (a.matrix*X).trace.re = agreedMass a b τ υ := by
    simp only [X, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, bin, agreedMass]
    rfl
  have square : X*Xᴴ = binnedEffect a b τ υ := by
    simp only [X, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, P, Q, self, Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    rw [Matrix.mul_sum, Finset.sum_eq_single l]
    · simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_assoc (window b υ l), (window_effect a τ l).2.2]
    · intro j _ hj
      rw [← Matrix.mul_assoc, Matrix.mul_assoc (window b υ l), disjoint_windows a τ hj.symm]
      simp
    · simp
  rw [←traceX, ←square]
  exact trace_variance a X
