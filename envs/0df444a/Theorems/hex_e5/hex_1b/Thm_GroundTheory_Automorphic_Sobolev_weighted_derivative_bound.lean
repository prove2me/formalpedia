-- Prove2me | Theorems.hex_e5.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_weighted_derivative_bound
-- name    : GroundTheory.Automorphic.Sobolev.weighted_derivative_bound
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:12:32.896111+00:00
-- url     : https://prove2.me/theorems/e51b8cee-5318-4e14-8f2d-8ef725645c4f
-- title:
--   Sobolev: weighted derivative bound
-- statement:
--   The Sobolev construction uses the weighted derivative bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoStep.lean#L638-L751
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoStep.lean#L638-L751

import Mathlib
import Definitions.hex_b2.hex_0d.Def_GroundTheory_AutomorphicForms_PartialDifferential_SqrtSumPdTMulSubLe
import Definitions.hex_42.hex_24.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory Finset
open scoped ContDiff
noncomputable section
variable {n : ℕ}

theorem GroundTheory.Automorphic.Sobolev.weighted_derivative_bound {m : ℕ} (hm : 1 ≤ m) {A : Finset (Fin n → ℕ)}
    {a : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℂ} (ha : ∀ α ∈ A, ContDiff ℝ ∞ (a α))
    {A₀ : ℝ} (hA₀0 : 0 ≤ A₀) (hA₀ : ∀ α ∈ A, ∀ x, ‖a α x‖ ≤ A₀) (hA : ∀ α ∈ A, mabs α ≤ m)
    {u : EuclideanSpace ℝ (Fin n) → ℂ} (hu : ContDiff ℝ ∞ u) (hu_c : HasCompactSupport u)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hPu : ∀ x ∈ U, diffOp A a u x = 0)
    {χ : EuclideanSpace ℝ (Fin n) → ℝ} (hχ : ContDiff ℝ ∞ χ) (h01 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχU : tsupport χ ⊆ U)
    {Ca Ma : ℝ} (hCa : 0 ≤ Ca) (hMa : 0 ≤ Ma)
    (hcoef : ∀ α ∈ A, ∀ x ∈ U, ∀ i, hsD i (a α) x ≤ Ca * Ma ^ i * i.factorial)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hE : ∀ v : EuclideanSpace ℝ (Fin n) → ℂ, ContDiff ℝ ∞ v → HasCompactSupport v →
      tsupport v ⊆ U → l2n (hsD m v) ≤
        C₀ * (l2n (fun x ↦ ‖diffOp A a v x‖) + ∑ j ∈ range m, l2n (hsD j v)))
    {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ (s i : ℕ) (x : EuclideanSpace ℝ (Fin n)), i ≤ m → i ≤ s →
      hsD i (fun y ↦ ((χ y : ℂ)) ^ s) x ≤ K * (s : ℝ) ^ i * χ x ^ (s - i)) :
    ∃ B L : ℝ, 0 ≤ B ∧ 1 ≤ L ∧ ∀ p : ℕ, wN χ u p ≤ B * L ^ p * (p : ℝ) ^ p := by sorry
