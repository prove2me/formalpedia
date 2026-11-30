-- Prove2me | Theorems.hex_ec.hex_0e.Thm_UpperTheory_Esk_InverseSeriesLemmas_enorm_smul_nonneg
-- name    : UpperTheory.Esk.InverseSeriesLemmas.enorm_smul_nonneg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:25:30.19889+00:00
-- url     : https://prove2.me/theorems/ec0ecbc1-78ec-597d-a284-8e110d6d5261
-- title:
--   Inverse Series Lemmas: enorm smul nonneg
-- statement:
--   The Inverse Series Lemmas construction uses the enorm smul nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/InverseSeriesSummable.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/InverseSeriesSummable.lean#L10-L11

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_f4.hex_b7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_InverseSeriesSummable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.InverseSeriesLemmas

theorem UpperTheory.Esk.InverseSeriesLemmas.enorm_smul_nonneg (r : ℝ) (hr : 0 ≤ r) (x : ℂ) : ‖r • x‖ₑ = ENNReal.ofReal r * ‖x‖ₑ := by sorry
