-- Prove2me | Theorems.hex_e4.hex_c8.Thm_LateralTheory_EtaleFoundations_etale_twisted_cup_graded_comm_of_flip_and_unique_pairing
-- name    : LateralTheory.EtaleFoundations.etale_twisted_cup_graded_comm_of_flip_and_unique_pairing
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:47:55.64752+00:00
-- url     : https://prove2.me/theorems/e4c8e386-c081-5eb4-b9e4-1e3e72699201
-- title:
--   Etale Foundations: etale twisted cup graded comm of flip and unique pairing
-- statement:
--   The Etale Foundations construction uses the etale twisted cup graded comm of flip and unique pairing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTwistedCupGradedCommOfFlipAndUniquePairing.lean#L29-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTwistedCupGradedCommOfFlipAndUniquePairing.lean#L29-L40

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_ad.hex_ca.Def_Development_EtaleCohomology_TateTwists_EtaleTwistedCupProductGradedCommutative
import Definitions.hex_2c.hex_f0.Def_Development_EtaleCohomology_TateTwists_EtaleTwistedCupGradedCommOfFlipAndUniquePairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC

theorem LateralTheory.EtaleFoundations.etale_twisted_cup_graded_comm_of_flip_and_unique_pairing (hflip : LateralTheory.EtaleFoundations.cc_cup_flip) (hex : LateralTheory.EtaleFoundations.cc_flip_ex)
    (htw : LateralTheory.EtaleFoundations.cc_twpair) : LateralTheory.EtaleFoundations.EtaleTwistedCupProductGradedCommutative := by sorry
