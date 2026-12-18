-- Prove2me | Theorems.hex_f8.hex_75.Thm_PositivityTheory_Rg_BcB_F_FX_Bo_IsoInv_holds
-- name    : PositivityTheory.Rg.BcB.F.FX.Bo.IsoInv_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T00:03:00.7679+00:00
-- url     : https://prove2.me/theorems/f875d0d9-94c1-5a9b-9967-58e69d2a25ff
-- title:
--   Bo: Iso Inv holds
-- statement:
--   The Bo construction uses the Iso Inv holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/StrictJoinCandidates/IntertwiningCandidates/IsoInv.lean#L54-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/StrictJoinCandidates/IntertwiningCandidates/IsoInv.lean#L54-L62

import Definitions.hex_f6.hex_8f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_StrictJoinCandidates_IntertwiningCandidates_StrictJoin
import Definitions.hex_93.hex_75.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_StrictJoinCandidates_IntertwiningCandidates_IsoInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.FX PositivityTheory.Rg.BcB.F.FX.Bo
open GlobalTheory.PRep IsoInverse

theorem PositivityTheory.Rg.BcB.F.FX.Bo.IsoInv_holds : IsoInv := by sorry
