-- Prove2me | Theorems.hex_e9.hex_d7.Thm_P2M_GlobalTheory_SWQ_continuous_Bd__c987466b2f34
-- name    : P2M_GlobalTheory_SWQ_continuous_Bd__c987466b2f34
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:13:40.885314+00:00
-- url     : https://prove2.me/theorems/e9d79b20-2f74-53ef-beb7-f2dc72dda10d
-- title:
--   P2 M Global Theory SWQ continuous Bd  c987466b2f34: P2 M Global Theory SWQ continuous Bd  c987466b2f34
-- statement:
--   The P2 M Global Theory SWQ continuous Bd  c987466b2f34 construction uses the P2 M Global Theory SWQ continuous Bd  c987466b2f34 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ContinuousBdGen.lean#L156-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ContinuousBdGen.lean#L156-L158

import Mathlib
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_8b.hex_82.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousBdGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
open scoped TensorProduct NNReal ENNReal
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.SWQ

theorem P2M_GlobalTheory_SWQ_continuous_Bd__c987466b2f34 {F : Type} [Field F] [NumberField F] {N : ℕ} (a : Fin N → F)
    (y : Fin N → AF F) : Continuous fun x => Bd (AF F) a x y := by sorry

alias «GlobalTheory».«SWQ».«continuous_Bd'» := P2M_GlobalTheory_SWQ_continuous_Bd__c987466b2f34
