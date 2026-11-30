-- Prove2me | Theorems.hex_fe.hex_11.Thm_PositivityTheory_HtPt_Cb_d1
-- name    : PositivityTheory.HtPt.Cb.d1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T05:27:13.771245+00:00
-- url     : https://prove2.me/theorems/fe11ad1e-d136-4215-8129-41425678bb23
-- title:
--   Cb: d1
-- statement:
--   The Cb construction uses the d1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CbBase.lean#L157-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/CbBase.lean#L157-L159

import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_cb.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_LogClosed
import Definitions.hex_d7.hex_1a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbBase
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
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Conj
open ReciprocityTheory.ChartRestriction.G.TB
variable {R : Type} [CommRing R] {d : ℕ} {l m n : ℕ}

theorem PositivityTheory.HtPt.Cb.d1 {x : Pt R n d} (hx : Z x) (f : PS R 1 d) (v : Fin n × Fin d) :
    pderiv R v (ev ![x] f) = ∑ c, ev ![x] (pderiv R ((0 : Fin 1), c) f) * pderiv R v (x c) := by sorry
