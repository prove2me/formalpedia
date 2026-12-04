-- Prove2me | Theorems.hex_e3.hex_ba.Thm_GlobalTheory_EtC_CurveNbhdExcision_ht_subsingleton_of_subsingleton
-- name    : GlobalTheory.EtC.CurveNbhdExcision.ht_subsingleton_of_subsingleton
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:44:01.742484+00:00
-- url     : https://prove2.me/theorems/e3ba16fb-1c5d-5b2c-b6d6-10b95536f2ca
-- title:
--   Curve Nbhd Excision: ht subsingleton of subsingleton
-- statement:
--   The Curve Nbhd Excision construction uses the ht subsingleton of subsingleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEtaleNbhdKillingCurveCohomologyClass.lean#L10-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEtaleNbhdKillingCurveCohomologyClass.lean#L10-L19

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_4c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdSelf
import Definitions.hex_2e.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyProdRingProjectionsBijectiveStatement
import Definitions.hex_9b.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalVanishingCohomologyStatement
import Definitions.hex_e6.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleNbhdKillingCurveCohomologyClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.CurveNbhdExcision

theorem GlobalTheory.EtC.CurveNbhdExcision.ht_subsingleton_of_subsingleton (q : ℕ) (Z : Type) [CommRing Z] [Subsingleton Z] (n i : ℤ) :
    Subsingleton (Ht q (sp Z) n i) := by sorry
