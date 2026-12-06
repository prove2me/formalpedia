-- Prove2me | Theorems.hex_db.hex_c3.Thm_PositivityTheory_Rg_Sw_HSt_farId_of
-- name    : PositivityTheory.Rg.Sw.HSt.farId_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:59:28.075358+00:00
-- url     : https://prove2.me/theorems/dbc31450-fb46-5759-b7f4-fe4b648ed039
-- title:
--   HSt: far Id of
-- statement:
--   The HSt construction uses the far Id of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/FarIdOf.lean#L13-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/FarIdOf.lean#L13-L66

import Definitions.hex_d7.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_DirSeries
import Definitions.hex_49.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_TopSeries
import Definitions.hex_b1.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_FarIdOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology
open scoped NNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.HSt.FarP

theorem PositivityTheory.Rg.Sw.HSt.farId_of (hC : CurveGR) (hF : FzDer) : FarId := by sorry
