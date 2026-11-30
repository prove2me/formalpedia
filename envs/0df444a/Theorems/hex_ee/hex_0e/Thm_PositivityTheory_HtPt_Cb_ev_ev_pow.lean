-- Prove2me | Theorems.hex_ee.hex_0e.Thm_PositivityTheory_HtPt_Cb_ev_ev_pow
-- name    : PositivityTheory.HtPt.Cb.ev_ev_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:08:58.516647+00:00
-- url     : https://prove2.me/theorems/ee0e479e-65c0-4911-a15a-bbcf2f03385e
-- title:
--   Cb: ev ev pow
-- statement:
--   The Cb construction uses the ev ev pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CbAlpha.lean#L54-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CbAlpha.lean#L54-L70

import Definitions.hex_28.hex_38.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbFrob
import Definitions.hex_9e.hex_a8.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbAlpha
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
variable {R : Type} [CommRing R] {d : ℕ}
variable (p : ℕ) [hp : Fact p.Prime] [CharP R p]

theorem PositivityTheory.HtPt.Cb.ev_ev_pow {φ : Pt R 1 d} (hφ : Z φ) (f : PS R 1 d) :
    ev ![φ] (ev (n := 1) ![ptPow R d p 0] f) =
      ev (n := 1) ![ptPow R d p 0] (ev ![fun i => MvPowerSeries.map (frobenius R p) (φ i)] f) := by sorry
