-- Prove2me | Theorems.hex_f4.hex_a7.Thm_P2M_GlobalTheory_Mem_R3_Rw_LevExt_isRes_unique__e388712ca47f
-- name    : P2M_GlobalTheory_Mem_R3_Rw_LevExt_isRes_unique__e388712ca47f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T23:43:06.68222+00:00
-- url     : https://prove2.me/theorems/f4a7e8f6-6093-5343-92a5-8e5984de3279
-- title:
--   P2 M Global Theory Mem R3 Rw Lev Ext is Res unique  e388712ca47f: P2 M Global Theory Mem R3 Rw Lev Ext is Res unique  e388712ca47f
-- statement:
--   The P2 M Global Theory Mem R3 Rw Lev Ext is Res unique  e388712ca47f construction uses the P2 M Global Theory Mem R3 Rw Lev Ext is Res unique  e388712ca47f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LiftCharactersAgreeOverEnlargedBase.lean#L28-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LiftCharactersAgreeOverEnlargedBase.lean#L28-L38

import Definitions.hex_c3.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqCjOneSmul
import Definitions.hex_2f.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseChangeEquivCrdOver
import Definitions.hex_ea.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterIdeleCharacterMatchUnique
import Definitions.hex_10.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftCharactersAgreeOverEnlargedBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Tr
open GlobalTheory.Mem.KeepRef GlobalTheory.Mem.R3.Rw.WeilExt
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Rw.LevExt
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem P2M_GlobalTheory_Mem_R3_Rw_LevExt_isRes_unique__e388712ca47f {D : D7} {χ : Formalism.L2.Host.HChar D.host.E} {P : Pl D.host.E} {c c' : (kP P)ˣ →* ℂˣ}
    (h : IsRes χ P c) (h' : IsRes χ P c') : c = c' := by sorry

alias «GlobalTheory».«Mem».«R3».«Rw».«LevExt».«isRes_unique'» := P2M_GlobalTheory_Mem_R3_Rw_LevExt_isRes_unique__e388712ca47f
