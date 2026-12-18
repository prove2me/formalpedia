-- Prove2me | Theorems.hex_fa.hex_95.Thm_P2M_PositivityTheory_Rg_BcB_F_PSeen_isLetter_t_eq_idem_lev__5139b2990584
-- name    : P2M_PositivityTheory_Rg_BcB_F_PSeen_isLetter_t_eq_idem_lev__5139b2990584
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:40:01.267336+00:00
-- url     : https://prove2.me/theorems/fa95a48e-f938-5563-84dd-ed40c33b617b
-- title:
--   P2 M Positivity Theory Rg Bc B F PSeen is Letter t eq idem lev  5139b2990584: P2 M Positivity Theory Rg Bc B F PSeen is Letter t eq idem lev  5139b2990584
-- statement:
--   The P2 M Positivity Theory Rg Bc B F PSeen is Letter t eq idem lev  5139b2990584 construction uses the P2 M Positivity Theory Rg Bc B F PSeen is Letter t eq idem lev  5139b2990584 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/AdelicHeckeBlocks/IsHeckeSmul.lean#L76-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/AdelicHeckeBlocks/IsHeckeSmul.lean#L76-L89

import Definitions.hex_95.hex_c5.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SeenTr
import Definitions.hex_f3.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_IsCompactMaximalPairPlace
import Definitions.hex_ae.hex_ab.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_PLocComm
import Definitions.hex_fa.hex_5d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_PFinConv
import Definitions.hex_e7.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_IsHeckeSmul
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_d6.hex_18.Thm_GlobalTheory_UnitaryHeckeBaseChange_IsIndicator_idem
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.LFun PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcN.F2 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.Bc.ArchbcB.B
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
open PositivityTheory.Rg.BcB.F.PSeen
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {n : ℕ} (d : LocData E n)

theorem P2M_PositivityTheory_Rg_BcB_F_PSeen_isLetter_t_eq_idem_lev__5139b2990584 {a : ℕ} {ha : a ≤ n} {L : LM d.kap a (n - a)} (hL : d.IsLetter a ha L) {w : Pl E}
    (hw : w ∈ d.B) : L.t w = idem (d.lev₂ a w) := by sorry

alias «PositivityTheory».«Rg».«BcB».«F».«PSeen».«isLetter_t_eq_idem_lev₂» := P2M_PositivityTheory_Rg_BcB_F_PSeen_isLetter_t_eq_idem_lev__5139b2990584
