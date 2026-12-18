-- Prove2me | Theorems.hex_e9.hex_fe.Thm_UpperTheory_Gal_productCup_of_system_rCup_of
-- name    : UpperTheory.Gal.productCup_of_system.rCup_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T01:41:36.818489+00:00
-- url     : https://prove2.me/theorems/e9fee4de-d8b1-5866-ad21-967e9410919f
-- title:
--   product Cup of system: r Cup of
-- statement:
--   The product Cup of system construction uses the r Cup of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/RCupOf.lean#L179-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/RCupOf.lean#L179-L260

import Mathlib
import Definitions.hex_62.hex_57.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_LiftFactorization
import Definitions.hex_7c.hex_eb.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_RCupOf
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

theorem UpperTheory.Gal.productCup_of_system.rCup_of :
    WdUni → RCup := by sorry
