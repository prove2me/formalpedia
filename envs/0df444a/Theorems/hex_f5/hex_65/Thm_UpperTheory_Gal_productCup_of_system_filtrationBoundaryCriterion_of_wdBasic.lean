-- Prove2me | Theorems.hex_f5.hex_65.Thm_UpperTheory_Gal_productCup_of_system_filtrationBoundaryCriterion_of_wdBasic
-- name    : UpperTheory.Gal.productCup_of_system.filtrationBoundaryCriterion_of_wdBasic
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T01:34:41.501805+00:00
-- url     : https://prove2.me/theorems/f565e045-69be-5b90-90a3-273e789fa04e
-- title:
--   product Cup of system: filtration Boundary Criterion of wd Basic
-- statement:
--   The product Cup of system construction uses the filtration Boundary Criterion of wd Basic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/FiltrationBoundaryCriterionOfWdBasic.lean#L187-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/FiltrationBoundaryCriterionOfWdBasic.lean#L187-L210

import Mathlib
import Definitions.hex_62.hex_57.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_LiftFactorization
import Definitions.hex_00.hex_e0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_FiltrationBoundaryCriterionOfWdBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KaehlerDifferential GlobalTheory.CechDR GlobalTheory.PD GlobalTheory.WH GlobalTheory.W1 UpperTheory.Gal.productCup_of_system
open scoped TensorProduct

theorem UpperTheory.Gal.productCup_of_system.filtrationBoundaryCriterion_of_wdBasic :
    WdBasic → FiltrationBoundaryCriterion := by sorry
