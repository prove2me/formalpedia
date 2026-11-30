-- Prove2me | Theorems.hex_e0.hex_43.Thm_GlobalTheory_T_linkExactLow_add_one_of_linkExactAff
-- name    : GlobalTheory.T.linkExactLow_add_one_of_linkExactAff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:10:09.956863+00:00
-- url     : https://prove2.me/theorems/e0435fc6-915e-50ea-a676-3dfe2b68fc79
-- title:
--   T: link Exact Low add one of link Exact Aff
-- statement:
--   The T construction uses the link Exact Low add one of link Exact Aff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/LinkExactLowAddOneOfLinkExactAff.lean#L51-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/HomologicalStability/LinkExactnessStability/LinkExactLowAddOneOfLinkExactAff.lean#L51-L54

import Mathlib
import Definitions.hex_3c.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LinkExactAff
import Definitions.hex_73.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SeqComplexExactAtOfAllLinksExactAt
import Definitions.hex_76.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SubClosedAndPermAndLinearEquivInvariantUniM
import Definitions.hex_ee.hex_3c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_LinkExactLowAddOneOfLinkExactAff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SeqCx Matrix
open GlobalTheory.SeqCx Matrix

theorem GlobalTheory.T.linkExactLow_add_one_of_linkExactAff : ∀ (R : Type) [CommRing R] (s n : ℕ), LinkExactAff R s n → LinkExactLow R s (n + 1) := by sorry
