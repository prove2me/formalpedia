-- Prove2me | solution 1 for Nonadditivity.Affinity.binned_core_packing
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:05:15.958805+00:00
-- url     : https://prove2.me/submissions/e1d56268-e13b-4bd7-8c22-8541a5fc98b5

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



















private theorem smul_spectral (U : unitary (Mat d)) (r : ℝ) (f : d → ℝ) :
    r • spectral U f = spectral U (fun i => r * f i) := by
  have h : r • Matrix.diagonal (fun i => (f i : ℂ)) =
      Matrix.diagonal (fun i => ((r*f i : ℝ) : ℂ)) := by
    ext i j : 1
    by_cases h : i=j <;> simp [h, Matrix.smul_apply, Complex.real_smul]
  unfold spectral
  rw [Unitary.conjStarAlgAut_apply, Unitary.conjStarAlgAut_apply, ← Matrix.smul_mul, ← Matrix.mul_smul, h]

omit [Fintype L] in
private theorem window_eq_cfc (a : DensityMatrix d) (τ : ℝ → Option L) (l : L) :
    window a τ l = cfc (Nonadditivity.Affinity.bit τ l) a.matrix := by
  rw [a.positive.isHermitian.cfc_eq]
  rfl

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
    (a : DensityMatrix d) (τ υ : ℝ → Option L) (scale : L → ℝ) (cap : ℝ)
    (hs : ∀ l, 0 ≤ scale l) (hcap : 0 ≤ cap)
    (hfix : ∀ k, Commute (T.output a).matrix (T.kraus k))
    (hlower : ∀ l i, τ (a.weights i) = some l → 1 ≤ scale l * a.weights i)
    (hupper : ∀ l j, υ ((T.output a).weights j) = some l → scale l * (T.output a).weights j ≤ cap) :
    T.map (binnedEffect a (T.output a) τ υ) ≤ cap • (1 : Mat d) := by
  let b := T.output a
  let P := window a τ
  let Q := window b υ
  have hQ (l : L) : (Q l)ᴴ = Q l := (Matrix.nonneg_iff_posSemidef.mp
    (window_effect b υ l).1).isHermitian.eq
  have hcomm (l : L) (k : I) : Commute (Q l) (T.kraus k) := by
    dsimp [Q]
    rw [window_eq_cfc]
    exact (hfix k).cfc_real _
  have bimodule (l : L) : T.map (Q l * P l * Q l) = Q l * T.map (P l) * Q l := by
    unfold KrausChannel.map
    rw [Matrix.mul_sum, Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    let V := T.kraus k
    have hc : Q l * V = V * Q l := (hcomm l k).eq
    have hd := congrArg Matrix.conjTranspose hc
    simp only [Matrix.conjTranspose_mul, hQ] at hd
    change V*(Q l * P l * Q l)*Vᴴ = Q l*(V*P l*Vᴴ)*Q l
    rw [show V*(Q l * P l * Q l)*Vᴴ = (V*Q l)*P l*(Q l*Vᴴ) by noncomm_ring, ← hc, ← hd]
    noncomm_ring
  have lo (l : L) : P l ≤ scale l • a.matrix := by
    rw [← spectral_weights a, smul_spectral]
    apply mono_spectral
    intro i
    by_cases h : τ (a.weights i) = some l
    · simpa [Nonadditivity.Affinity.bit, h] using hlower l i h
    · simpa [Nonadditivity.Affinity.bit, h] using mul_nonneg (hs l) (a.weights_nonneg i)
  have map_le (l : L) : T.map (P l) ≤ scale l • b.matrix := by
    have h := T.map_posSemidef _ (Matrix.le_iff.mp (lo l))
    change (T.linearMap (scale l • a.matrix-P l)).PosSemidef at h
    rw [map_sub, T.linearMap.map_smul_of_tower] at h
    exact h
  have hi (l : L) : Q l*(scale l • b.matrix)*Q l ≤ cap • Q l := by
    rw [← spectral_weights b, smul_spectral]
    dsimp only [Q, window]
    rw [m_spectral, m_spectral, smul_spectral]
    apply mono_spectral
    intro j
    by_cases h : υ (b.weights j) = some l
    · simpa [Nonadditivity.Affinity.bit, h] using hupper l j h
    · simp [Nonadditivity.Affinity.bit, h]
  change T.linearMap (∑ l, Q l*P l*Q l) ≤ _
  rw [map_sum]
  calc
    _ ≤ ∑ l, cap • Q l := by
      apply Finset.sum_le_sum
      intro l _
      change T.map (Q l * P l * Q l) ≤ _
      rw [bimodule]
      apply le_trans _ (hi l)
      have h := (Matrix.le_iff.mp (map_le l)).mul_mul_conjTranspose_same (Q l)
      simpa only [hQ, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.le_iff] using h
    _ ≤ _ := by rw [← Finset.smul_sum]; exact smul_le_smul_of_nonneg_left (window_sum_le b υ) hcap
