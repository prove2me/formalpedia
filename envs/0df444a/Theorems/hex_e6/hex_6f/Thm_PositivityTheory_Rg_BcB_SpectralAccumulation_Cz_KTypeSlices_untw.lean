-- Prove2me | Theorems.hex_e6.hex_6f.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_KTypeSlices_untw
-- name    : PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.KTypeSlices.untw
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T13:45:58.988181+00:00
-- url     : https://prove2.me/theorems/e66f4ca9-a6c2-5074-a0c9-159ad541c101
-- title:
--   KType Slices: untw
-- statement:
--   The KType Slices construction uses the untw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/PTypesT.lean#L78-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/PTypesT.lean#L78-L85

import Definitions.hex_f6.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_SplitInv
import Definitions.hex_71.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PProjA
import Definitions.hex_06.hex_aa.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PIndMapB
import Definitions.hex_a7.hex_6c.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PTypesT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Cz PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.KTypeSlices
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.KTypeSlices.untw {n : ℕ} {V : Submodule ℂ (Sm E n)} {z : ℂ} {ψ : Sm E n} (hψ : ψ ∈ tw V z) (h0 : ψ ≠ 0)
    {K' : Subgroup (GL (Fin n) (Af E))} {W' : Submodule ℂ (Kinf E n → ℂ)} (hT : SpectralAccumulation.TypeB K' W' ψ)
    (hK' : K' ≤ detKer n) : ∃ χ ∈ V, χ ≠ 0 ∧ SpectralAccumulation.TypeB K' W' χ := by sorry
