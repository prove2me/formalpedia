-- Prove2me | Theorems.hex_ef.hex_be.Thm_UpperTheory_Esk_HalfPlaneMeasureLemmas_hasDerivAt_F
-- name    : UpperTheory.Esk.HalfPlaneMeasureLemmas.hasDerivAt_F
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:08:16.09907+00:00
-- url     : https://prove2.me/theorems/efbe9baf-3bc0-45f7-8012-4802732b1107
-- title:
--   Half Plane Measure Lemmas: has Deriv At F
-- statement:
--   The Half Plane Measure Lemmas construction uses the has Deriv At F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HalfPlaneMeasureInvariantProof.lean#L33-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HalfPlaneMeasureInvariantProof.lean#L33-L41

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_74.hex_df.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HalfPlaneMeasureInvariantProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.HalfPlaneMeasureLemmas
open UpperTheory.Esk

theorem UpperTheory.Esk.HalfPlaneMeasureLemmas.hasDerivAt_F (g : GL (Fin 2) ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    HasDerivAt (F g) ((g.val.det : ℂ) / den g z ^ 2) z := by sorry
