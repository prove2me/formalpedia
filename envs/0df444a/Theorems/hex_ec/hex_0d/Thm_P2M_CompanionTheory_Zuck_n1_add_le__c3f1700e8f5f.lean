-- Prove2me | Theorems.hex_ec.hex_0d.Thm_P2M_CompanionTheory_Zuck_n1_add_le__c3f1700e8f5f
-- name    : P2M_CompanionTheory_Zuck_n1_add_le__c3f1700e8f5f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:55:06.614107+00:00
-- url     : https://prove2.me/theorems/ec0d77b4-9e6c-518e-9074-4ed1a3def3ba
-- title:
--   P2 M Companion Theory Zuck n1 add le  c3f1700e8f5f: P2 M Companion Theory Zuck n1 add le  c3f1700e8f5f
-- statement:
--   The P2 M Companion Theory Zuck n1 add le  c3f1700e8f5f construction uses the P2 M Companion Theory Zuck n1 add le  c3f1700e8f5f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ZuckermanCommutation/ZuckermanFunctors/Bridge.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ZuckermanCommutation/ZuckermanFunctors/Bridge.lean#L12-L15

import Definitions.hex_5e.hex_05.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_ShiftApply
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_7f.hex_34.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_Bridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open CompanionTheory CompanionTheory.Zuck
open BranchingSupport Formalism.FourierDecayAlt.ThreeDimData

theorem P2M_CompanionTheory_Zuck_n1_add_le__c3f1700e8f5f {n : ℕ} (x y : Fin n → ℤ) : n1 (x + y) ≤ n1 x + n1 y := by sorry

alias «CompanionTheory».«Zuck».«n1_add_le'» := P2M_CompanionTheory_Zuck_n1_add_le__c3f1700e8f5f
