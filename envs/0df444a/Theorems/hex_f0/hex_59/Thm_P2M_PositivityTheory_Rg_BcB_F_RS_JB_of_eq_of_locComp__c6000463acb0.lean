-- Prove2me | Theorems.hex_f0.hex_59.Thm_P2M_PositivityTheory_Rg_BcB_F_RS_JB_of_eq_of_locComp__c6000463acb0
-- name    : P2M_PositivityTheory_Rg_BcB_F_RS_JB_of_eq_of_locComp__c6000463acb0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:32:21.342041+00:00
-- url     : https://prove2.me/theorems/f0599291-c7f9-5383-b3d1-2ceba5b06560
-- title:
--   P2 M Positivity Theory Rg Bc B F RS JB of eq of loc Comp  c6000463acb0: P2 M Positivity Theory Rg Bc B F RS JB of eq of loc Comp  c6000463acb0
-- statement:
--   The P2 M Positivity Theory Rg Bc B F RS JB of eq of loc Comp  c6000463acb0 construction uses the P2 M Positivity Theory Rg Bc B F RS JB of eq of loc Comp  c6000463acb0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/LocalSeparation/OfEqOfLocComp.lean#L78-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/LocalSeparation/OfEqOfLocComp.lean#L78-L83

import Definitions.hex_fb.hex_c6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LocalSeparation_ParabolicInductionCongr
import Definitions.hex_8a.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicProductEquivProductOfPartition
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_e1.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EquivContraLocComp
import Definitions.hex_b7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EquivOfISupRange
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Definitions.hex_f3.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTwistDiscreteCsd
import Definitions.hex_97.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LocalSeparation_OfEqOfLocComp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun Formalism.L2.Host
open GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.ProdReorder
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcB.F.RS.JB
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem P2M_PositivityTheory_Rg_BcB_F_RS_JB_of_eq_of_locComp__c6000463acb0 {w : HeightOneSpectrum (𝓞 E)} {x y : Σ M : ℕ, Submodule ℂ (Sm E M)}
    (hxy : x = y) (hV : IsDiscrete x.2) (σ : SmIrr (GL (Fin x.1) (w.adicCompletion E)))
    (σ' : SmIrr (GL (Fin y.1) (w.adicCompletion E))) (h : IsLocCompGL x.2 w σ) (h' : IsLocCompGL y.2 w σ') :
    IrrGL.of σ.ρ σ.smooth σ.irred = IrrGL.of σ'.ρ σ'.smooth σ'.irred := by sorry

alias «PositivityTheory».«Rg».«BcB».«F».«RS».«JB».«of_eq_of_locComp'» := P2M_PositivityTheory_Rg_BcB_F_RS_JB_of_eq_of_locComp__c6000463acb0
