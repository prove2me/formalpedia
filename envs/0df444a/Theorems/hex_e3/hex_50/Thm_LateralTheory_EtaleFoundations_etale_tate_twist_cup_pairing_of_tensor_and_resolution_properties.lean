-- Prove2me | Theorems.hex_e3.hex_50.Thm_LateralTheory_EtaleFoundations_etale_tate_twist_cup_pairing_of_tensor_and_resolution_properties
-- name    : LateralTheory.EtaleFoundations.etale_tate_twist_cup_pairing_of_tensor_and_resolution_properties
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:04:23.628033+00:00
-- url     : https://prove2.me/theorems/e350db16-8acc-5e56-8f21-d1c12dc4b7e8
-- title:
--   Etale Foundations: etale tate twist cup pairing of tensor and resolution properties
-- statement:
--   The Etale Foundations construction uses the etale tate twist cup pairing of tensor and resolution properties property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTateTwistCupPairingOfTensorAndResolutionPro.lean#L27-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTateTwistCupPairingOfTensorAndResolutionPro.lean#L27-L56

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_26.hex_b7.Def_Development_EtaleCohomology_TateTwists_EtaleTwistResolutionPairingCupUnique
import Definitions.hex_51.hex_61.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistCupPairingOfTensorAndResolutionPro
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations

theorem LateralTheory.EtaleFoundations.etale_tate_twist_cup_pairing_of_tensor_and_resolution_properties (h1 : twpair_tens_ex) (h2 : twpair_tens_univ) (h3 : twpair_tens_twres)
    (h4 : twpair_twres_ext) (h5 : twpair_cup_compat) (h6 : twpair_zc_fun) : LateralTheory.EtaleFoundations.EtaleTwistResolutionPairingCupUnique := by sorry
