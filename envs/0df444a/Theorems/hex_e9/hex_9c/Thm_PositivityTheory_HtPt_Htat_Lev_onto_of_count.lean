-- Prove2me | Theorems.hex_e9.hex_9c.Thm_PositivityTheory_HtPt_Htat_Lev_onto_of_count
-- name    : PositivityTheory.HtPt.Htat.Lev.onto_of_count
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:48:47.72406+00:00
-- url     : https://prove2.me/theorems/e99c3ec3-1ec8-5310-b475-eecb28f5e422
-- title:
--   Lev: onto of count
-- statement:
--   The Lev construction uses the onto of count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatLev.lean#L25-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatLev.lean#L25-L48

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_1d.hex_60.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HTChartExists
import Definitions.hex_e4.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_TwoWeightEqOneAddRoot
import Definitions.hex_7e.hex_12.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WeilPairingBaseChangeUnit
import Definitions.hex_22.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsGenericWeilPairing
import Definitions.hex_87.hex_cd.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open GlobalTheory.CompanionTheory.Ar ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open PositivityTheory.HtPt.Htat.Lev

theorem PositivityTheory.HtPt.Htat.Lev.onto_of_count {La Q : Type} [AddCommGroup La] [Module.Finite ℤ La] [Group Q] (m : ℕ) (hm : 0 < m)
    (ev ev' : La → Q) (hadd : ∀ a b, ev (a + b) = ev a * ev b) (hker : ∀ a, ev a = 1 ↔ ∃ b, a = m • b)
    (hon : ∀ x, x ^ m = 1 ↔ ∃ a, ev a = x)
    (hadd' : ∀ a b, ev' (a + b) = ev' a * ev' b) (hker' : ∀ a, ev' a = 1 ↔ ∃ b, a = m • b)
    (ht : ∀ a, ev' a ^ m = 1) (x : Q) (hx : x ^ m = 1) : ∃ a, ev' a = x := by sorry
