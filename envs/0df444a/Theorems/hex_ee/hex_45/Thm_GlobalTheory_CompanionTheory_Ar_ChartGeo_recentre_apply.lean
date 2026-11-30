-- Prove2me | Theorems.hex_ee.hex_45.Thm_GlobalTheory_CompanionTheory_Ar_ChartGeo_recentre_apply
-- name    : GlobalTheory.CompanionTheory.Ar.ChartGeo.recentre_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:02:41.070316+00:00
-- url     : https://prove2.me/theorems/ee45072d-596a-5f97-a4e7-fa1500e0e4bb
-- title:
--   Chart Geo: recentre apply
-- statement:
--   The Chart Geo construction uses the recentre apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SncChartLocalNormalForm.lean#L40-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SncChartLocalNormalForm.lean#L40-L42

import Mathlib
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_3a.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncChartLocalNormalForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ChartGeo
open Topology

theorem GlobalTheory.CompanionTheory.Ar.ChartGeo.recentre_apply {n : ℕ} (t₀ : Fin n → ℂ) (ρ : ℝ) (π : Equiv.Perm (Fin n)) (u : Fin n → ℂ) (i : Fin n) :
    HodgeMetric.recentre t₀ ρ π u i = t₀ i + (ρ : ℂ) * u (π i) := by sorry
