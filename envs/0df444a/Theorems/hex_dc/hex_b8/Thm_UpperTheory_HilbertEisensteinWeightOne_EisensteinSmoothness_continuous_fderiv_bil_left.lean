-- Prove2me | Theorems.hex_dc.hex_b8.Thm_UpperTheory_HilbertEisensteinWeightOne_EisensteinSmoothness_continuous_fderiv_bil_left
-- name    : UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness.continuous_fderiv_bil_left
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:07:15.893269+00:00
-- url     : https://prove2.me/theorems/dcb89527-1327-4bc8-bea0-d9931e7140fe
-- title:
--   Eisenstein Smoothness: continuous fderiv bil left
-- statement:
--   The Eisenstein Smoothness construction uses the continuous fderiv bil left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/HasFDerivAtIntegralSchwartzBilin.lean#L50-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/HilbertEisenstein/HasFDerivAtIntegralSchwartzBilin.lean#L50-L59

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

theorem UpperTheory.HilbertEisensteinWeightOne.EisensteinSmoothness.continuous_fderiv_bil_left (Ψ : 𝓢(V, ℂ)) (B : V →L[ℝ] X →L[ℝ] V) (x : X) :
    Continuous fun v => fderiv ℝ (fun x => Ψ (B v x)) x := by sorry
