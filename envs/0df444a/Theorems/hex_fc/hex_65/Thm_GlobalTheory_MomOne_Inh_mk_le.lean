-- Prove2me | Theorems.hex_fc.hex_65.Thm_GlobalTheory_MomOne_Inh_mk_le
-- name    : GlobalTheory.MomOne.Inh.mk_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:53:09.508604+00:00
-- url     : https://prove2.me/theorems/fc65d21a-6f55-529d-83d1-ce6d6b5e49e0
-- title:
--   Inh: mk le
-- statement:
--   The Inh construction uses the mk le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NormNatEqOne.lean#L7-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NormNatEqOne.lean#L7-L18

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_49.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NormNatEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Cardinal
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.Inh

theorem GlobalTheory.MomOne.Inh.mk_le {A X : Type} [MetricSpace X] (f : A → X) (hf : DenseRange f) (hA : #A ≤ 𝔠) :
    #X ≤ 𝔠 := by sorry
