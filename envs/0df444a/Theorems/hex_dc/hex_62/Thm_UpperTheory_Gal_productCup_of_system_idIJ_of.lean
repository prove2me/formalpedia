-- Prove2me | Theorems.hex_dc.hex_62.Thm_UpperTheory_Gal_productCup_of_system_idIJ_of
-- name    : UpperTheory.Gal.productCup_of_system.idIJ_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T02:00:05.835673+00:00
-- url     : https://prove2.me/theorems/dc62b938-4e81-58b2-879c-f78408c8c497
-- title:
--   product Cup of system: id IJ of
-- statement:
--   The product Cup of system construction uses the id IJ of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/RatioMemRB.lean#L108-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/RatioMemRB.lean#L108-L121

import Mathlib
import Definitions.hex_5a.hex_4a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_DualForm
import Definitions.hex_06.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KahlerFormsOverSubalgebraStandardOpenIffPowSmulStatement
import Definitions.hex_41.hex_fb.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_RatioMemRB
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

theorem UpperTheory.Gal.productCup_of_system.idIJ_of :
    IdJ → ActsLin → GoodZ → IdIJ := by sorry
