-- Prove2me | Theorems.hex_e2.hex_1c.Thm_P2M_PositivityTheory_Rg_BcB_CG_ReproL_one_mem_GLs__c547936304c9
-- name    : P2M_PositivityTheory_Rg_BcB_CG_ReproL_one_mem_GLs__c547936304c9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:10:26.079907+00:00
-- url     : https://prove2.me/theorems/e21c4008-45d9-5cdc-a77c-993a02c1abfb
-- title:
--   P2 M Positivity Theory Rg Bc B CG Repro L one mem GLs  c547936304c9: P2 M Positivity Theory Rg Bc B CG Repro L one mem GLs  c547936304c9
-- statement:
--   The P2 M Positivity Theory Rg Bc B CG Repro L one mem GLs  c547936304c9 construction uses the P2 M Positivity Theory Rg Bc B CG Repro L one mem GLs  c547936304c9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PReproC.lean#L23-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PReproC.lean#L23-L23

import Definitions.hex_c7.hex_bf.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PReproB
import Definitions.hex_8d.hex_92.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PReproCa
import Definitions.hex_00.hex_2f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PReproCb
import Definitions.hex_81.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_MultHasCompactSupport
import Definitions.hex_2a.hex_88.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PReproC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
open scoped ContDiff ComplexConjugate InnerProductSpace
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.CG.ReproL
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}

theorem P2M_PositivityTheory_Rg_BcB_CG_ReproL_one_mem_GLs__c547936304c9 : (1 : Mat N) ∈ GLs N := by sorry

alias «PositivityTheory».«Rg».«BcB».«CG».«ReproL».«one_mem_GLs'» := P2M_PositivityTheory_Rg_BcB_CG_ReproL_one_mem_GLs__c547936304c9
