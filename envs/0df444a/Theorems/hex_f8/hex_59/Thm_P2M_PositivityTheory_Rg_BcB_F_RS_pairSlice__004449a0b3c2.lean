-- Prove2me | Theorems.hex_f8.hex_59.Thm_P2M_PositivityTheory_Rg_BcB_F_RS_pairSlice__004449a0b3c2
-- name    : P2M_PositivityTheory_Rg_BcB_F_RS_pairSlice__004449a0b3c2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:24:18.780484+00:00
-- url     : https://prove2.me/theorems/f85924fa-88b4-5b68-bebf-5394f073deb8
-- title:
--   P2 M Positivity Theory Rg Bc B F RS pair Slice  004449a0b3c2: P2 M Positivity Theory Rg Bc B F RS pair Slice  004449a0b3c2
-- statement:
--   The P2 M Positivity Theory Rg Bc B F RS pair Slice  004449a0b3c2 construction uses the P2 M Positivity Theory Rg Bc B F RS pair Slice  004449a0b3c2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/LocalSeparation/PPairSat.lean#L88-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/LocalSeparation/PPairSat.lean#L88-L101

import Definitions.hex_fa.hex_79.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ReadMod
import Definitions.hex_d5.hex_1c.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LocalSeparation_PPairSat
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
open PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.RS
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}

theorem P2M_PositivityTheory_Rg_BcB_F_RS_pairSlice__004449a0b3c2 {U₁ : Submodule ℂ (Sm E a)} {U₂ : Submodule ℂ (Sm E b)} {G : H E a b → ℂ}
    (hG : G ∈ pairSpace U₁ U₂) (x : GA E a) : ∃ φ ∈ U₂, ∀ y, φ.1 y = G (x, y) := by sorry

alias «PositivityTheory».«Rg».«BcB».«F».«RS».«pairSlice₂» := P2M_PositivityTheory_Rg_BcB_F_RS_pairSlice__004449a0b3c2
