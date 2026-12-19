-- Prove2me | Theorems.hex_f0.hex_bf.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_admissible_discrete_spaces
-- name    : PositivityTheory.Rg.BcB.SpectralAccumulation.admissible_discrete_spaces
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:38:59.11355+00:00
-- url     : https://prove2.me/theorems/f0bfd1cf-f683-508e-9d51-f4963a9ebc8a
-- title:
--   Spectral Accumulation: admissible discrete spaces
-- statement:
--   The Spectral Accumulation construction uses the admissible discrete spaces property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/ContinuousAdmissibleReps/AdmissibleDiscreteSpaces.lean#L127-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/ContinuousAdmissibleReps/AdmissibleDiscreteSpaces.lean#L127-L156

import Definitions.hex_27.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_AllLeaves
import Definitions.hex_31.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PPrAdm
import Definitions.hex_8e.hex_d4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_ContinuousAdmissibleReps_AdmissibleDiscreteSpaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.LevelTypeProj PositivityTheory.Rg.Rs
open PositivityTheory.Rg.BcB.SpectralAccumulation
open AdmDiscPf

theorem PositivityTheory.Rg.BcB.SpectralAccumulation.admissible_discrete_spaces : AdmDisc := by sorry
