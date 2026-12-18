-- Prove2me | Theorems.hex_fa.hex_cd.Thm_PositivityTheory_Rg_BcB_F_FA_fmOne_of
-- name    : PositivityTheory.Rg.BcB.F.FA.fmOne_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:13:52.20058+00:00
-- url     : https://prove2.me/theorems/facdb5da-ab20-529c-ae82-ad55af50f7c9
-- title:
--   FA: fm One of
-- statement:
--   The FA construction uses the fm One of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/FrameReading/LocalActionPowers/FactorActionAlgebra.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/FrameReading/LocalActionPowers/FactorActionAlgebra.lean#L15-L16

import Definitions.hex_d8.hex_a0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_LocalActionPowers_Psmall
import Definitions.hex_82.hex_18.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_LocalActionPowers_Pfmone
import Definitions.hex_18.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_LocalActionPowers_FmTermZero
import Definitions.hex_1f.hex_4e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_LocalActionPowers_Pfmpow
import Definitions.hex_d8.hex_69.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_BlkGrowth
import Definitions.hex_e3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelIndexNeZeroOfOpen
import Definitions.hex_46.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairMaximalCompactOpenCompact
import Definitions.hex_8e.hex_59.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_LocalActionPowers_FactorActionAlgebra
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.FA

theorem PositivityTheory.Rg.BcB.F.FA.fmOne_of (h1 : IntHint) (h2 : Slots) (h3 : FinConv) : Tail.FmOne := by sorry
