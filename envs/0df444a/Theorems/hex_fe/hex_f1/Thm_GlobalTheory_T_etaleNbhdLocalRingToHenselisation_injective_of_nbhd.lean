-- Prove2me | Theorems.hex_fe.hex_f1.Thm_GlobalTheory_T_etaleNbhdLocalRingToHenselisation_injective_of_nbhd
-- name    : GlobalTheory.T.etaleNbhdLocalRingToHenselisation_injective_of_nbhd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:51:13.579021+00:00
-- url     : https://prove2.me/theorems/fef149ba-71a8-59ad-8e4c-8bab48941b49
-- title:
--   T: etale Nbhd Local Ring To Henselisation injective of nbhd
-- statement:
--   The T construction uses the etale Nbhd Local Ring To Henselisation injective of nbhd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleNbhdLocalRingToHenselisationInjectiveOfNbhdStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleNbhdLocalRingToHenselisationInjectiveOfNbhdStatement.lean#L7-L8

import Mathlib
import Definitions.hex_02.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleNbhdLocalRingToHenselisationInjectiveOfNbhd
import Mathlib
import Definitions.hex_f4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstPreorder
import Definitions.hex_97.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleNbhdLocalRingToHenselisationInjectiveOfNbhdStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Henselisation
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.etaleNbhdLocalRingToHenselisation_injective_of_nbhd : ∀ (R : Type) [CommRing R] [IsLocalRing R] (i : EtNbhd R), Function.Injective (Hens.of i) := by sorry
