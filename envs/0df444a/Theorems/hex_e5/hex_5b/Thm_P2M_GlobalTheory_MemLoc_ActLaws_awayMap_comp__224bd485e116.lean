-- Prove2me | Theorems.hex_e5.hex_5b.Thm_P2M_GlobalTheory_MemLoc_ActLaws_awayMap_comp__224bd485e116
-- name    : P2M_GlobalTheory_MemLoc_ActLaws_awayMap_comp__224bd485e116
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T08:31:48.482841+00:00
-- url     : https://prove2.me/theorems/e55b8657-8289-5228-8372-909a4a2f87d8
-- title:
--   P2 M Global Theory Mem Loc Act Laws away Map comp  224bd485e116: P2 M Global Theory Mem Loc Act Laws away Map comp  224bd485e116
-- statement:
--   The P2 M Global Theory Mem Loc Act Laws away Map comp  224bd485e116 construction uses the P2 M Global Theory Mem Loc Act Laws away Map comp  224bd485e116 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodRingsGaloisActionLawsFrobeniusComm.lean#L104-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodRingsGaloisActionLawsFrobeniusComm.lean#L104-L108

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_dc.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PadicIntHomUnique
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_b3.hex_24.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisLoc
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_a3.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodRingsGaloisActionLawsFrobeniusComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.ActLaws
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]

theorem P2M_GlobalTheory_MemLoc_ActLaws_awayMap_comp__224bd485e116 (f g k : Per.Ainf l →+* Per.Ainf l) (e : ∀ x, k x = g (f x)) (x : Per.AinfP l) :
    Per.extP k x = Per.extP g (Per.extP f x) := by sorry

alias «GlobalTheory».«MemLoc».«ActLaws».«awayMap_comp₂» := P2M_GlobalTheory_MemLoc_ActLaws_awayMap_comp__224bd485e116
