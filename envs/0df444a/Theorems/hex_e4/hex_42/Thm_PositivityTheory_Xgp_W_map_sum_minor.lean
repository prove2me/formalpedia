-- Prove2me | Theorems.hex_e4.hex_42.Thm_PositivityTheory_Xgp_W_map_sum_minor
-- name    : PositivityTheory.Xgp.W.map_sum_minor
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:09:39.213674+00:00
-- url     : https://prove2.me/theorems/e442f3c3-7380-547a-9d71-44a69a63309d
-- title:
--   W: map sum minor
-- statement:
--   The W construction uses the map sum minor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MapSumMinor.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/MapSumMinor.lean#L17-L21

import Mathlib
import Definitions.hex_76.hex_63.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_ExistsFlagFrame
import Definitions.hex_0e.hex_50.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MapSumMinor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.W
open GlobalTheory.CompanionTheory.Ar.PB.MinorCalc
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {L : Type} [Field L]
  {y : (Σ k, ι k) → Φ} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ} (M : FlagModel y Ψ N j)

theorem PositivityTheory.Xgp.W.map_sum_minor {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (u : Finset (Fin N) → R)
    (H : Matrix (Fin N) (Fin N) R) (J : Finset (Fin N)) :
    f (∑ I, u I * minorIJ H I J) = ∑ I, f (u I) * minorIJ (H.map f) I J := by sorry
