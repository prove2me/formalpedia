-- Prove2me | Theorems.hex_df.hex_7d.Thm_GlobalTheory_T_continuous_right_convolution_bounded_integrable
-- name    : GlobalTheory.T.continuous_right_convolution_bounded_integrable
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:26:53.755154+00:00
-- url     : https://prove2.me/theorems/df7db801-a416-4715-b4b4-b8062ae23cb4
-- title:
--   T: continuous right convolution bounded integrable
-- statement:
--   The T construction uses the continuous right convolution bounded integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContinuousRightConvolutionBoundedIntegrableStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContinuousRightConvolutionBoundedIntegrableStatement.lean#L5-L6

import Mathlib
import Definitions.hex_36.hex_06.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousRightConvolutionBoundedIntegrable
import Definitions.hex_22.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousRightConvolutionBoundedIntegrableStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.continuous_right_convolution_bounded_integrable : ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {H : Subgroup G} (m : Measure H) (α : H → ℂ), Integrable α m → ∀ (φ : G → ℂ), Continuous φ → ∀ B : ℝ, (∀ g, ‖φ g‖ ≤ B) → Continuous (fun x => ∫ h, α h * φ (x * (h : G)) ∂m) := by sorry
