-- Prove2me | Theorems.hex_fe.hex_8a.Thm_PositivityTheory_HtPt_Cb_ad_zero_left
-- name    : PositivityTheory.HtPt.Cb.ad_zero_left
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:07:04.676137+00:00
-- url     : https://prove2.me/theorems/fe8a1220-4d22-57f1-9da8-302bdbc14d53
-- title:
--   Cb: ad zero left
-- statement:
--   The Cb construction uses the ad zero left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FirstPowerEqProdAt.lean#L134-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FirstPowerEqProdAt.lean#L134-L138

import Definitions.hex_d7.hex_1a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbBase
import Definitions.hex_d2.hex_cf.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FirstPowerEqProdAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Cb
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open ReciprocityTheory.ChartRestriction.G.TB
variable {R : Type} [CommRing R] {d n : ℕ} {O : Type} [CommRing O] [StarRing O] (B : FB R d O)
variable {x y z w : Pt R n d}

theorem PositivityTheory.HtPt.Cb.ad_zero_left (a : O) (hz : Z z) : ev ![0, z] (B.ad a) = 1 := by sorry
