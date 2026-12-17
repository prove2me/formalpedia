-- Prove2me | Theorems.hex_fb.hex_b3.Thm_P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_LV_act_fin_apply__5d6851f3cab9
-- name    : P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_LV_act_fin_apply__5d6851f3cab9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T17:10:36.524764+00:00
-- url     : https://prove2.me/theorems/fbb38568-9824-5e95-ad30-e677eeffa337
-- title:
--   P2 M Positivity Theory Rg Bc B Spectral Accumulation LV act fin apply  5d6851f3cab9: P2 M Positivity Theory Rg Bc B Spectral Accumulation LV act fin apply  5d6851f3cab9
-- statement:
--   The P2 M Positivity Theory Rg Bc B Spectral Accumulation LV act fin apply  5d6851f3cab9 construction uses the P2 M Positivity Theory Rg Bc B Spectral Accumulation LV act fin apply  5d6851f3cab9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LimitPairSpaces/MultOperatorShiftsTwist.lean#L142-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LimitPairSpaces/MultOperatorShiftsTwist.lean#L142-L143

import Definitions.hex_3f.hex_92.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LimitPairSpaces_MultTendsto
import Definitions.hex_b8.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommuteRtOfMemZalg
import Definitions.hex_05.hex_d9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TensorOperatorTrees_TrStable
import Definitions.hex_bd.hex_cd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TensorOperatorTrees_TwShift
import Definitions.hex_01.hex_16.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LimitPairSpaces_MultOperatorShiftsTwist
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act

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
open PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.E
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_LV_act_fin_apply__5d6851f3cab9 {N : ℕ} (g : GL (Fin N) (Af E)) (φ : Sm E N) (x : GA E N) :
    (act (.fin g) φ).1 x = φ.1 (x * finGL E N g) := by sorry

alias «PositivityTheory».«Rg».«BcB».«SpectralAccumulation».«LV».«act_fin_apply'» := P2M_PositivityTheory_Rg_BcB_SpectralAccumulation_LV_act_fin_apply__5d6851f3cab9
