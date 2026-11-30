-- Prove2me | Theorems.hex_e3.hex_29.Thm_PositivityTheory_HtPt_Cb_jac_cancel
-- name    : PositivityTheory.HtPt.Cb.jac_cancel
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:36:21.693237+00:00
-- url     : https://prove2.me/theorems/e3293bff-8436-55d7-832b-f136f46212e3
-- title:
--   Cb: jac cancel
-- statement:
--   The Cb construction uses the jac cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CbFrob.lean#L42-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CbFrob.lean#L42-L71

import Definitions.hex_d2.hex_cf.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FirstPowerEqProdAt
import Definitions.hex_d0.hex_a6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CoeffEvPowOne
import Definitions.hex_28.hex_38.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbFrob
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
variable {R : Type} [CommRing R] {d m n : ℕ}

theorem PositivityTheory.HtPt.Cb.jac_cancel (G : FGLaw R d) {x : Pt R n d} (hx : Z x) (v : Fin d → PS R n d)
    (h : ∀ j, ∑ c, v c * ev ![x, 0] (pderiv R ((1 : Fin 2), j) (G.F c)) = 0) (c : Fin d) : v c = 0 := by sorry
