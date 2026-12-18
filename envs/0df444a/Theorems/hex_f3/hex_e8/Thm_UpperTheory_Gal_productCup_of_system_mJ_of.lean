-- Prove2me | Theorems.hex_f3.hex_e8.Thm_UpperTheory_Gal_productCup_of_system_mJ_of
-- name    : UpperTheory.Gal.productCup_of_system.mJ_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T01:31:54.644364+00:00
-- url     : https://prove2.me/theorems/f3e820d4-2f46-553a-a8bf-018ce331d3d0
-- title:
--   product Cup of system: m J of
-- statement:
--   The product Cup of system construction uses the m J of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/WdUniImpliesMJ.lean#L43-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/WdUniImpliesMJ.lean#L43-L108

import Mathlib
import Definitions.hex_62.hex_57.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_LiftFactorization
import Definitions.hex_b4.hex_91.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_WdUniImpliesMJ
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

theorem UpperTheory.Gal.productCup_of_system.mJ_of :
    WdUni → MJ := by sorry
