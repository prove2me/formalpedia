-- Prove2me | Theorems.hex_fd.hex_55.Thm_GlobalTheory_IsoTriv_frameSt_of
-- name    : GlobalTheory.IsoTriv.frameSt_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:25:28.533082+00:00
-- url     : https://prove2.me/theorems/fd55c371-7669-5332-8a02-e27e446f13d8
-- title:
--   Iso Triv: frame St of
-- statement:
--   The Iso Triv construction uses the frame St of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameSeriesExpSumOfActionLinearLogUnit.lean#L56-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameSeriesExpSumOfActionLinearLogUnit.lean#L56-L99

import Mathlib
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvIsIntMapMap
import Definitions.hex_9e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameSeriesExpSumOfActionLinearLogUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IsoTriv
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open ReciprocityTheory.ChartRestriction.G.TB (dAct)

theorem GlobalTheory.IsoTriv.frameSt_of (hAct : ActSt) (hUnit : UnitSt) : FrameSt := by sorry
