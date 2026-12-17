-- Prove2me | Theorems.hex_e0.hex_0a.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_LV_finiteDimensional_type_space_of_disc
-- name    : PositivityTheory.Rg.BcB.SpectralAccumulation.LV.finiteDimensional_type_space_of_disc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:32:17.857275+00:00
-- url     : https://prove2.me/theorems/e00aba82-b9e2-5981-a219-27aebe59e962
-- title:
--   LV: finite Dimensional type space of disc
-- statement:
--   The LV construction uses the finite Dimensional type space of disc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LimitPairSpaces/FiniteDimensionalTypeSpaceOfDisc.lean#L54-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LimitPairSpaces/FiniteDimensionalTypeSpaceOfDisc.lean#L54-L173

import Definitions.hex_a0.hex_02.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LimitPairSpaces_TypeBOfMemTypSp
import Definitions.hex_ec.hex_c2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PTypes
import Definitions.hex_f4.hex_9e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LimitPairSpaces_FiniteDimensionalTypeSpaceOfDisc
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.LV
open PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.KTypeSlices
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem PositivityTheory.Rg.BcB.SpectralAccumulation.LV.finiteDimensional_type_space_of_disc (hA : AdmDisc) {N : ℕ} (K : Subgroup (GL (Fin N) (Af E)))
    (hK : IsOpen (K : Set (GL (Fin N) (Af E)))) (W : Submodule ℂ (Kinf E N → ℂ)) [hW : FiniteDimensional ℂ W] :
    ∀ {n : ℕ} (t : Tr E n), n ≤ N → t.Disc → FiniteDimensional ℂ (TypSp (Kf N K n) (Wf N W n) t.space) := by sorry
