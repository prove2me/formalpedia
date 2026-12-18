-- Prove2me | Theorems.hex_e4.hex_ca.Thm_PositivityTheory_Rg_BcB_F_F0_archEx_of_compat
-- name    : PositivityTheory.Rg.BcB.F.F0.archEx_of_compat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T05:43:44.433351+00:00
-- url     : https://prove2.me/theorems/e4caab87-fc4f-5df7-81de-a58905292184
-- title:
--   F0: arch Ex of compat
-- statement:
--   The F0 construction uses the arch Ex of compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/HyperbolicEntryBounds/ArchPlug.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/HyperbolicEntryBounds/ArchPlug.lean#L8-L9

import Definitions.hex_5e.hex_d6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_HyperbolicEntryBounds_ArchTop
import Definitions.hex_bf.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_TrMulComm
import Definitions.hex_8b.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveFinal
import Definitions.hex_fc.hex_10.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_HyperbolicEntryBounds_ArchPlug
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.F0
open PositivityTheory.Rg.BcB.CG

theorem PositivityTheory.Rg.BcB.F.F0.archEx_of_compat (hC : PositivityTheory.Rg.BcB.CG.CompatEx) : PositivityTheory.Rg.BcB.F.ArchEx := by sorry
