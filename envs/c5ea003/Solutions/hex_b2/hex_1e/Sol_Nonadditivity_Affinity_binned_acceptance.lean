-- Prove2me | solution 1 for Nonadditivity.Affinity.binned_acceptance
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:07:19.866655+00:00
-- url     : https://prove2.me/submissions/43d68844-6cfd-4f5c-b7f0-18583634fb18

import Definitions.hex_84.hex_95.Def_Nonadditivity_AdjointPurity
import Definitions.hex_53.hex_f0.Def_CapacityGap_Affinity
import Definitions.hex_e7.hex_ca.Def_CapacityGap_Flagged
import Definitions.hex_30.hex_84.Def_CapacityGap_WindowTests
import Definitions.hex_d5.hex_51.Def_Nonadditivity_ChannelExtensions
import Definitions.hex_91.hex_f2.Def_Nonadditivity_Channels
import Definitions.hex_e8.hex_a2.Def_Nonadditivity_Entropy
import Definitions.hex_a5.hex_20.Def_Nonadditivity_StateEnsembles
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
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
import Theorems.hex_46.hex_36.Thm_Nonadditivity_Affinity_spectral_pair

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

























theorem trace_mono (A : Mat d) (hA : A.PosSemidef) {B C : Mat d}
    (h : B ≤ C) : (A*B).trace.re ≤ (A*C).trace.re := by
  have htr := (RCLike.nonneg_iff.mp (AdjointPurity.trace_mul_nonneg hA (Matrix.le_iff.mp h))).1
  change 0 ≤ (A*(C-B)).trace.re at htr
  simpa only [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, sub_nonneg] using htr


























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

private theorem sum_spectral {I : Type*} [Fintype I] (U : unitary (Mat d)) (f : I → d → ℝ) :
    (∑ k, spectral U (f k)) = spectral U (fun i => ∑ k, f k i) := by
  unfold spectral
  rw [← map_sum]
  congr 1
  ext i j : 1
  by_cases h : i=j <;> simp [Matrix.sum_apply, h]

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









omit [Fintype L] in
private theorem mass_props (a : DensityMatrix d) (τ : ℝ → Option L) (l : L) :
    0 ≤ Nonadditivity.Affinity.binMass a τ l ∧ Nonadditivity.Affinity.binMass a τ l ≤ a.matrix ∧
      Nonadditivity.Affinity.binMass a τ l * window a τ l = Nonadditivity.Affinity.binMass a τ l ∧
      window a τ l * Nonadditivity.Affinity.binMass a τ l = Nonadditivity.Affinity.binMass a τ l := by
  refine ⟨(spectral_psd _ _ (fun i => mul_nonneg (a.weights_nonneg i) (bit_nonneg _ _ _))).nonneg,
    ?_, ?_, ?_⟩
  · rw [← spectral_weights a]
    apply mono_spectral
    intro i
    unfold Nonadditivity.Affinity.bit
    split <;> simp [a.weights_nonneg]
  all_goals
    unfold Nonadditivity.Affinity.binMass window
    rw [m_spectral]
    congr 1
    funext i
    unfold Nonadditivity.Affinity.bit; split <;> simp

private theorem mass_sum (a : DensityMatrix d) (τ : ℝ → Option L)
    (hc : ∀ i, τ (a.weights i) = none → a.weights i = 0) : ∑ l, Nonadditivity.Affinity.binMass a τ l = a.matrix := by
  unfold Nonadditivity.Affinity.binMass
  rw [sum_spectral, ← spectral_weights a]
  congr 1
  funext i
  cases h : τ (a.weights i) with
  | none => simp [hc i h]
  | some l => simp [Nonadditivity.Affinity.bit, h, mul_ite]





private theorem accepted_bin (A B P Q : Mat d) (hB : 0 ≤ B) (hBA : B ≤ A)
    (hP : 0 ≤ P) (hQ : Qᴴ = Q) (hBP : B*P=B) (hPB : P*B=B) :
    2*(B*Q).trace.re - B.trace.re ≤ (A*(Q*P*Q)).trace.re := by
  let J := 1-Q
  have hJ : Jᴴ = J := by simp [J, hQ]
  have h₁ := (Matrix.nonneg_iff_posSemidef.mp hP).mul_mul_conjTranspose_same J
  rw [hJ] at h₁
  have hpos := (RCLike.nonneg_iff.mp (AdjointPurity.trace_mul_nonneg
    (Matrix.nonneg_iff_posSemidef.mp hB) h₁)).1
  have hcyc : (B*Q*P).trace = (B*Q).trace := by rw [Matrix.trace_mul_cycle, hPB]
  have heq : B*(J*P*J) = B*P - B*P*Q - B*Q*P + B*(Q*P*Q) := by
    dsimp [J]; noncomm_ring
  rw [heq, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, hcyc, hBP] at hpos
  change 0 ≤ (B.trace.re - (B*Q).trace.re - (B*Q).trace.re + (B*(Q*P*Q)).trace.re) at hpos
  have h₂ := (Matrix.nonneg_iff_posSemidef.mp hP).mul_mul_conjTranspose_same Q
  rw [hQ] at h₂
  have hm := trace_mono _ h₂ hBA
  rw [Matrix.trace_mul_comm (Q*P*Q) B, Matrix.trace_mul_comm (Q*P*Q) A] at hm
  linarith only [hpos, hm]







open Channels





end Nonadditivity.Affinity

end

/-! Spectral window tests from the pair law of finite, possibly singular density matrices. -/

open Nonadditivity
open Nonadditivity.Affinity
open Entropy
open scoped Matrix ComplexOrder MatrixOrder
variable {d : Type*} [Fintype d] [DecidableEq d]
variable {L : Type*} [Fintype L] [DecidableEq L]

theorem solution (a b : DensityMatrix d) (τ υ : ℝ → Option L)
    (hc : ∀ i, τ (a.weights i) = none → a.weights i = 0) :
    1-2*(1-agreedMass a b τ υ) ≤ (a.matrix * binnedEffect a b τ υ).trace.re := by
  let B := Nonadditivity.Affinity.binMass a τ
  let P := window a τ
  let Q := window b υ
  have h (l : L) := accepted_bin a.matrix (B l) (P l) (Q l) (mass_props a τ l).1
    (mass_props a τ l).2.1 (window_effect a τ l).1
    (Matrix.nonneg_iff_posSemidef.mp (window_effect b υ l).1).isHermitian.eq
    (mass_props a τ l).2.2.1 (mass_props a τ l).2.2.2
  have hh := Finset.sum_le_sum (fun l (_ : l ∈ Finset.univ) => h l)
  have hag : (∑ l, (B l*Q l).trace.re) = agreedMass a b τ υ := by
    unfold agreedMass
    apply Finset.sum_congr rfl
    intro l _
    apply spectral_pair
  have hsum : (∑ l, (B l).trace.re) = 1 := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, show ∑ l, B l = a.matrix from mass_sum a τ hc,
      a.normalized, Complex.one_re]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hag, hsum, ← Complex.re_sum, ← Matrix.trace_sum,
    ← Matrix.mul_sum] at hh
  change _ ≤ (a.matrix * (∑ l, Q l * P l * Q l)).trace.re
  linarith only [hh]
