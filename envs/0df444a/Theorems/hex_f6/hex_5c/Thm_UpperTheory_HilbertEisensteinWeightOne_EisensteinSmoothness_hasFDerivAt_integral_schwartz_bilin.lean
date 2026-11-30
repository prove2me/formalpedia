-- Prove2me | Theorems.hex_f6.hex_5c.Thm_UpperTheory_HilbertEisensteinWeightOne_EisensteinSmoothness_hasFDerivAt_integral_schwartz_bilin
-- name    : UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness.hasFDerivAt_integral_schwartz_bilin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:25:03.959875+00:00
-- url     : https://prove2.me/theorems/f65cc8f1-e5ba-491b-b15a-6bf7f0b2029c
-- title:
--   Eisenstein Smoothness: has FDeriv At integral schwartz bilin
-- statement:
--   The Eisenstein Smoothness construction uses the has FDeriv At integral schwartz bilin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/HasFDerivAtIntegralSchwartzBilin.lean#L119-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/HasFDerivAtIntegralSchwartzBilin.lean#L119-L140

import Mathlib
import Definitions.hex_42.hex_f4.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_HasFDerivAtIntegralSchwartzBilin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped SchwartzMap ContDiff
noncomputable section
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness
set_option linter.unusedSectionVars false
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable (Ψ : 𝓢(V, ℂ)) (B : V →L[ℝ] X →L[ℝ] V) {U : Set X} (hU : IsOpen U) {c : ℝ} (hc : 0 < c)
    (hB : ∀ x ∈ U, ∀ v, c * ‖v‖ ≤ ‖B v x‖)
    {κ : α → ℂ} {w : α → V} (hκ : AEStronglyMeasurable κ μ) (hw : AEStronglyMeasurable w μ)
    {k : ℕ} (hint : Integrable (fun a => ‖κ a‖ * ((1 + ‖w a‖) ^ k)⁻¹) μ)
include hU hc hB hκ hw hint

theorem UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness.hasFDerivAt_integral_schwartz_bilin {x : X} (hx : x ∈ U) :
    HasFDerivAt (fun x => ∫ a, κ a * Ψ (B (w a) x) ∂μ)
      (∫ a, κ a • fderiv ℝ (fun x => Ψ (B (w a) x)) x ∂μ) x := by sorry
