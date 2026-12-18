-- Prove2me | Theorems.hex_e9.hex_16.Thm_UpperTheory_Gal_productCup_of_system_subQEx_of
-- name    : UpperTheory.Gal.productCup_of_system.subQEx_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T01:37:15.013253+00:00
-- url     : https://prove2.me/theorems/e916b466-a7ea-5320-b628-e633252af5d1
-- title:
--   product Cup of system: sub QEx of
-- statement:
--   The product Cup of system construction uses the sub QEx of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PSubQEx.lean#L163-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PSubQEx.lean#L163-L258

import Mathlib
import Definitions.hex_62.hex_57.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_LiftFactorization
import Definitions.hex_b3.hex_2d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PSubQEx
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
open UpperTheory.Gal.productCup_of_system.SubquotientExact

theorem UpperTheory.Gal.productCup_of_system.subQEx_of :
    RS → WdBasic → SubQEx := by sorry
