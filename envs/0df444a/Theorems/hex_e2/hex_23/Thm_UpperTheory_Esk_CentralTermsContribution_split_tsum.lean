-- Prove2me | Theorems.hex_e2.hex_23.Thm_UpperTheory_Esk_CentralTermsContribution_split_tsum
-- name    : UpperTheory.Esk.CentralTermsContribution.split_tsum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:07:47.257854+00:00
-- url     : https://prove2.me/theorems/e2235f71-7ece-51ed-82f3-57aca2acdfe4
-- title:
--   Central Terms Contribution: split tsum
-- statement:
--   The Central Terms Contribution construction uses the split tsum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/SplitTsum.lean#L8-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/SplitTsum.lean#L8-L15

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_51.hex_b8.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_SplitTsum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open UpperTheory UpperTheory.Esk UpperTheory.Esk.CentralTermsContribution
open Classical

theorem UpperTheory.Esk.CentralTermsContribution.split_tsum {G : Type} (P : G → Prop) (f : G → ℂ) (hf : Summable fun g => ‖f g‖) :
    ∑' g, f g = (∑' g, if P g then f g else 0) + ∑' g, if P g then 0 else f g := by sorry
