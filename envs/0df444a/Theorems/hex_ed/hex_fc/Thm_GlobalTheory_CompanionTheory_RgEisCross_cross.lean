-- Prove2me | Theorems.hex_ed.hex_fc.Thm_GlobalTheory_CompanionTheory_RgEisCross_cross
-- name    : GlobalTheory.CompanionTheory.RgEisCross.cross
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T11:57:20.51796+00:00
-- url     : https://prove2.me/theorems/edfcbc20-4d33-46b1-ac8c-8659caf8caa9
-- title:
--   Rg Eis Cross: cross
-- statement:
--   The Rg Eis Cross construction uses the cross property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CrossingOfWallsAndHeights.lean#L23-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CrossingOfWallsAndHeights.lean#L23-L145

import Mathlib
import Definitions.hex_89.hex_c6.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_StripEntire
import Definitions.hex_14.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HolomorphicSeriesUniformTubeStatement
import Definitions.hex_2d.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionInvarianceCosetSumStatement
import Definitions.hex_82.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetSeriesSummableShiftedStatement
import Definitions.hex_24.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoarseLipschitzExponentialEstimateStatement
import Definitions.hex_d7.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrossingOfWallsAndHeights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology PositivityTheory.RgEis
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisCross

theorem GlobalTheory.CompanionTheory.RgEisCross.cross (hSec : SecLaw) (hHt : HtLip) (hSt : PiLocalization₂) (hWL : WallLaw) : Cross := by sorry
