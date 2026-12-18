-- Prove2me | Theorems.hex_eb.hex_9a.Thm_UpperTheory_Gal_productCup_of_system_actsLin_of
-- name    : UpperTheory.Gal.productCup_of_system.actsLin_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T01:49:35.784902+00:00
-- url     : https://prove2.me/theorems/eb9ab6dc-5f02-5f6b-97e1-d024f6453d23
-- title:
--   product Cup of system: acts Lin of
-- statement:
--   The product Cup of system construction uses the acts Lin of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PActsLin.lean#L62-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/PActsLin.lean#L62-L158

import Mathlib
import Definitions.hex_5a.hex_4a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_DualForm
import Definitions.hex_0b.hex_d8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_PActsLin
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

theorem UpperTheory.Gal.productCup_of_system.actsLin_of :
    ActsLin := by sorry
