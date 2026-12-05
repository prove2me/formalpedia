-- Prove2me | solution 1 for Nonadditivity.Affinity.binned_local_test
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:07:52.03045+00:00
-- url     : https://prove2.me/submissions/988c41e4-a2d6-453d-a64a-0cdc2b453ad0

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
import Theorems.hex_b2.hex_1e.Thm_Nonadditivity_Affinity_binned_acceptance
import Theorems.hex_ce.hex_8a.Thm_Nonadditivity_Affinity_binned_core_packing

/-! Umegaki affinity and arbitrary binary acceptance effects in finite dimension. -/
noncomputable section
namespace Nonadditivity.Affinity
open Entropy
open scoped Matrix ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator
open WithLp

variable {d : Type*} [Fintype d] [DecidableEq d]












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

private theorem window_sum_le (a : DensityMatrix d) (τ : ℝ → Option L) : ∑ l, window a τ l ≤ 1 := by
  unfold window
  rw [sum_spectral, ← spec_one (basis a)]
  apply mono_spectral
  intro i
  cases h : τ (a.weights i) <;> simp [Nonadditivity.Affinity.bit, h]



theorem binned_effect_bounds (a b : DensityMatrix d) (τ υ : ℝ → Option L) :
    0 ≤ binnedEffect a b τ υ ∧ binnedEffect a b τ υ ≤ 1 := by
  have hQ (l : L) := window_effect b υ l
  have hP (l : L) := window_effect a τ l
  have hs (l : L) : (window b υ l)ᴴ = window b υ l :=
    (Matrix.nonneg_iff_posSemidef.mp (hQ l).1).isHermitian.eq
  constructor
  · apply Finset.sum_nonneg
    intro l _
    simpa only [hs] using ((Matrix.nonneg_iff_posSemidef.mp (hP l).1).mul_mul_conjTranspose_same
      (window b υ l)).nonneg
  · apply le_trans _ (window_sum_le b υ)
    apply Finset.sum_le_sum
    intro l _
    have h := (Matrix.le_iff.mp (hP l).2.1).mul_mul_conjTranspose_same (window b υ l)
    simpa only [hs, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, (hQ l).2.2,
      ← Matrix.le_iff] using h



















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









































open Channels

theorem solution {I : Type*} [Fintype I] (T : KrausChannel d d I)
    (a : DensityMatrix d) (τ υ : ℝ → Option L) (z : L → ℝ) (K ω : ℝ)
    (hK : 0 < K) (hz : ∀ l, 0 < z l)
    (hc : ∀ i, τ (a.weights i) = none → a.weights i = 0)
    (hfix : ∀ k, Commute (T.output a).matrix (T.kraus k))
    (hlower : ∀ l i, τ (a.weights i) = some l → K*z l ≤ a.weights i)
    (hupper : ∀ l j, υ ((T.output a).weights j) = some l → (T.output a).weights j ≤ Real.exp ω*z l) :
    let b := T.output a
    let P := binnedEffect a b τ υ
    0 ≤ P ∧ P ≤ 1 ∧ 1-2*(1-agreedMass a b τ υ) ≤ (a.matrix*P).trace.re ∧
      T.map P ≤ (K⁻¹ * Real.exp ω) • (1 : Mat d) := by
  refine ⟨(binned_effect_bounds a _ τ υ).1, (binned_effect_bounds a _ τ υ).2,
    binned_acceptance a _ τ υ hc, ?_⟩
  apply binned_core_packing T a τ υ (fun l => (K*z l)⁻¹) _ (fun l => (inv_pos.mpr (mul_pos hK (hz l))).le)
    (mul_nonneg (inv_nonneg.mpr hK.le) (Real.exp_pos _).le) hfix
  · intro l i h
    rw [inv_mul_eq_div, one_le_div (mul_pos hK (hz l))]
    exact hlower l i h
  · intro l j h
    rw [inv_mul_eq_div, div_le_iff₀ (mul_pos hK (hz l))]
    calc
      _ ≤ Real.exp ω * z l := hupper l j h
      _ = _ := by field_simp
