-- Prove2me | Theorems.hex_e3.hex_d2.Thm_PositivityTheory_HtPt_Cb_deriv_second_first_form_zero
-- name    : PositivityTheory.HtPt.Cb.deriv_second_first_form_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:07:51.935629+00:00
-- url     : https://prove2.me/theorems/e3d23ef1-0d29-5d04-82cd-7b0b1c1b34fe
-- title:
--   Cb: deriv second first form zero
-- statement:
--   The Cb construction uses the deriv second first form zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CbFrob.lean#L143-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CbFrob.lean#L143-L152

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
variable {O : Type} [CommRing O]
variable [StarRing O] (B : FB R d O)

theorem PositivityTheory.HtPt.Cb.deriv_second_first_form_zero {z : Pt R n d} (hz : Z z) (c : Fin d) : ev ![0, 0, z] (pderiv R ((1 : Fin 3), c) B.ph1) = 0 := by sorry
