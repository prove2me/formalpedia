-- Prove2me | Theorems.hex_e6.hex_75.Thm_AnalyticReference_An_sum_Ioi_tele
-- name    : AnalyticReference.An.sum_Ioi_tele
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:24:19.85849+00:00
-- url     : https://prove2.me/theorems/e67578ce-3e7d-5f09-964a-2402ce2d3da5
-- title:
--   An: sum Ioi tele
-- statement:
--   The An construction uses the sum Ioi tele property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/ReferenceGeometryHolomorphicInverse.lean#L24-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/ReferenceGeometryHolomorphicInverse.lean#L24-L30

import Definitions.hex_7a.hex_f3.Def_Development_WeilBound_CoreStatements_CentralCharts_IsCoeffAtOfSmul
import Definitions.hex_8d.hex_c9.Def_Development_WeilBound_CoreStatements_CentralCharts_ChartAnalytic
import Definitions.hex_38.hex_d9.Def_Development_WeilBound_CoreStatements_CentralCharts_OneLeDimFl
import Definitions.hex_92.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptFlagXdegStatement
import Definitions.hex_08.hex_74.Def_Development_WeilBound_CoreStatements_CentralCharts_ReferenceGeometryHolomorphicInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights.LowerBoundFree
open Filter Topology

theorem AnalyticReference.An.sum_Ioi_tele {N : ℕ} (g : ℕ → ℝ) (i : Fin N) :
    ∑ k ∈ Finset.Ioi i, (g ((k : ℕ) + 1) - g k) = g N - g ((i : ℕ) + 1) := by sorry
