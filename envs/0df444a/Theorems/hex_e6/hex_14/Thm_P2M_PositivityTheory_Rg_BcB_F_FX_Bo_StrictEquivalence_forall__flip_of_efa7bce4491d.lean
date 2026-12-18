-- Prove2me | Theorems.hex_e6.hex_14.Thm_P2M_PositivityTheory_Rg_BcB_F_FX_Bo_StrictEquivalence_forall__flip_of_efa7bce4491d
-- name    : P2M_PositivityTheory_Rg_BcB_F_FX_Bo_StrictEquivalence_forall__flip_of_efa7bce4491d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-17T23:51:51.128405+00:00
-- url     : https://prove2.me/theorems/e6145547-e4e0-5b6f-8ca1-58f5de38213b
-- title:
--   P2 M Positivity Theory Rg Bc B F FX Bo Strict Equivalence forall  flip of efa7bce4491d: P2 M Positivity Theory Rg Bc B F FX Bo Strict Equivalence forall  flip of efa7bce4491d
-- statement:
--   The P2 M Positivity Theory Rg Bc B F FX Bo Strict Equivalence forall  flip of efa7bce4491d construction uses the P2 M Positivity Theory Rg Bc B F FX Bo Strict Equivalence forall  flip of efa7bce4491d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/StrictJoinCandidates/IntertwiningCandidates/StrictEqv.lean#L40-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/StrictJoinCandidates/IntertwiningCandidates/StrictEqv.lean#L40-L45

import Definitions.hex_f6.hex_8f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_StrictJoinCandidates_IntertwiningCandidates_StrictJoin
import Definitions.hex_da.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_LocalCompatibilityGL_FixedMonoBo
import Definitions.hex_99.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_StrictJoinCandidates_IntertwiningCandidates_StrictEqv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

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
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.SpectralAccumulation
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.FX PositivityTheory.Rg.BcB.F.FX.Bo
open PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.RS
open PositivityTheory.Rg.BcB.F.FX.Bo.StrictEquivalence
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem P2M_PositivityTheory_Rg_BcB_F_FX_Bo_StrictEquivalence_forall__flip_of_efa7bce4491d {α : Type} {R S : α → α → Prop} {p : α → Prop} (hRS : ∀ x y, p x → R x y → S y x) :
    ∀ {l l' : List α}, (∀ x ∈ l, p x) → List.Forall₂ R l l' → List.Forall₂ S l' l
  := by sorry

alias «PositivityTheory».«Rg».«BcB».«F».«FX».«Bo».«StrictEquivalence».«forall₂_flip_of» := P2M_PositivityTheory_Rg_BcB_F_FX_Bo_StrictEquivalence_forall__flip_of_efa7bce4491d
