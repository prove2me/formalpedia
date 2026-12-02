-- Prove2me | Theorems.hex_f8.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_PtsSegreChartFibreSum_mem_fibre_of_chart_10eeffb4b41b
-- name    : P2M_GroundTheory_Heights__Heights_PtsSegreChartFibreSum_mem_fibre_of_chart_10eeffb4b41b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T09:42:48.018416+00:00
-- url     : https://prove2.me/theorems/f86d705a-b76e-5225-b803-d380bb7295ec
-- title:
--   P2 M Ground Theory Heights  Heights Pts Segre Chart Fibre Sum mem fibre of chart 10eeffb4b41b: P2 M Ground Theory Heights  Heights Pts Segre Chart Fibre Sum mem fibre of chart 10eeffb4b41b
-- statement:
--   The P2 M Ground Theory Heights  Heights Pts Segre Chart Fibre Sum mem fibre of chart 10eeffb4b41b construction uses the P2 M Ground Theory Heights  Heights Pts Segre Chart Fibre Sum mem fibre of chart 10eeffb4b41b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PPtsSegreChartFibreSum.lean#L107-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PPtsSegreChartFibreSum.lean#L107-L120

import Mathlib
import Definitions.hex_b9.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsSegreChartFibreSum
import Definitions.hex_40.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreChartZeroSet
import Definitions.hex_51.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreChartProjFinite
import Definitions.hex_e9.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreChartDim
import Definitions.hex_fb.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PDiscriminantSheetCover
import Definitions.hex_17.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFibreBound
import Definitions.hex_5b.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_Assembly
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_06.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterOsgood
import Definitions.hex_71.hex_5d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PPtsSegreChartFibreSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MeasureTheory Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Geo (MRing HermLine IsSmoothHerm IsArithVar IsGoodProj IsMultiHomogIdeal IsMultiHomog
  IsSheet IsSectionOn sheetDensity pot segre mcPts bsmul logNorm)
open ComplexSets
open GroundTheory.Heights₂.Heights.PtsSegreChartFibreSum
variable {K : Type*} [Fintype K] [DecidableEq K] {ι : K → Type*} [∀ k, Fintype (ι k)]
omit [DecidableEq K]

theorem P2M_GroundTheory_Heights__Heights_PtsSegreChartFibreSum_mem_fibre_of_chart_10eeffb4b41b {e m : ℕ} {P : Ideal (MRing ι)} {σ : Fin m ≃ ((k : K) → ι k)}
    {i : (k : K) → ι k} {Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)} (hΨ0 : ∀ w, Ψ w 0 = w i)
    {x : Fin m → ℂ} (hx : x ∈ segreChartSet P σ i) :
    (fun i' => x (σ.symm i')) ∈ ReciprocityTheory.ChartRestriction.G.Geo.fibre P Ψ (chartProjMatrix σ Ψ *ᵥ x) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«PtsSegreChartFibreSum».«mem_fibre_of_chart» := P2M_GroundTheory_Heights__Heights_PtsSegreChartFibreSum_mem_fibre_of_chart_10eeffb4b41b
