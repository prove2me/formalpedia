-- Prove2me | Theorems.hex_dd.hex_a8.Thm_GlobalTheory_EtC_CurveNbhdExcision_main
-- name    : GlobalTheory.EtC.CurveNbhdExcision.main
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:40:13.391792+00:00
-- url     : https://prove2.me/theorems/dda86fb1-5515-53dd-b299-18e94703dd3b
-- title:
--   Curve Nbhd Excision: main
-- statement:
--   The Curve Nbhd Excision construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEtaleNbhdKillingCurveCohomologyClass.lean#L26-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEtaleNbhdKillingCurveCohomologyClass.lean#L26-L39

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_4c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdSelf
import Definitions.hex_2e.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyProdRingProjectionsBijectiveStatement
import Definitions.hex_9b.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalVanishingCohomologyStatement
import Definitions.hex_e6.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleNbhdKillingCurveCohomologyClass
import Theorems.hex_ab.hex_0c.Thm_GlobalTheory_EtC_HCElements_main
import Theorems.hex_00.hex_ab.Thm_GlobalTheory_EtC_HCZero_main
import Theorems.hex_13.hex_7b.Thm_GlobalTheory_EtC_RingContH_main
import Theorems.hex_31.hex_9e.Thm_GlobalTheory_EtC_RingCont_main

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

theorem GlobalTheory.EtC.CurveNbhdExcision.main : ∀ (q : ℕ) [NeZero q] (k B : Type) [Field k] [IsAlgClosed k] [CommRing B] [IsDedekindDomain B] [Algebra k B] [Algebra.FiniteType k B], IsUnit (q : k) → ∀ f : B, f ≠ 0 → ∀ (n i : ℤ), 0 < n → ∀ x : Ht q (sp B) n i, ∃ (A' : Type) (_ : CommRing A') (_ : Algebra B A'), IsExcisionNbhd B A' f ∧ pull _ (spMap (algebraMap B A')) _ _ x = 0 := by sorry
