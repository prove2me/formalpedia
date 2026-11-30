-- Prove2me | Theorems.hex_dd.hex_fa.Thm_PositivityTheory_HtPt_Ca_pairH_adj
-- name    : PositivityTheory.HtPt.Ca.pairH_adj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:02:46.312614+00:00
-- url     : https://prove2.me/theorems/ddfa6d4c-8a14-4f27-a7c6-44939225c9f3
-- title:
--   Ca: pair H adj
-- statement:
--   The Ca construction uses the pair H adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/BilinearPartAx3.lean#L150-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/BilinearPartAx3.lean#L150-L163

import Definitions.hex_10.hex_27.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Comp1IdentityLeft
import Definitions.hex_af.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CanonA
import Definitions.hex_e9.hex_d0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_BilinearPartAx3
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ca
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
variable {R : Type} [CommRing R] {d : ℕ}
variable {O : Type} [CommRing O] [StarRing O]

theorem PositivityTheory.HtPt.Ca.pairH_adj (B : FB R d O) (a : O) (y y' : (Fin d → R) × (Fin d → R)) :
    pairH B (rhoH B a y) y' = pairH B y (rhoH B (star a) y') := by sorry
