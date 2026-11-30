-- Prove2me | Theorems.hex_de.hex_61.Thm_PositivityTheory_Xgp_sq_limit_sum_unif
-- name    : PositivityTheory.Xgp.sq_limit.sum_unif
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:10:52.611145+00:00
-- url     : https://prove2.me/theorems/de617947-8d22-586a-a7f3-6757d59ebf2b
-- title:
--   sq limit: sum unif
-- statement:
--   The sq limit construction uses the sum unif property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XSqLimit.lean#L57-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XSqLimit.lean#L57-L86

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_5a.hex_3b.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_ContinuousOnLogNormSec
import Definitions.hex_53.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticSystemRegularityProperties
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_f6.hex_3c.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XSqLimit
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.sq_limit
open scoped ContDiff
variable {e : ℕ} {X : Type} [TopologicalSpace X]

theorem PositivityTheory.Xgp.sq_limit.sum_unif (A : FinHolAtlas e X) {U : Set X} (hU : IsOpen U) {ι : Type} [Fintype ι]
    (ph : ι → X → ℝ) (phT : ι → ℝ → X → ℝ) (c : ι → ℝ) (cst : ℝ)
    (hC2 : ∀ i, ∀ j, ∀ K ⊆ (A.chart j).target ∩ (A.chart j).symm ⁻¹' U, IsCompact K →
      TendstoUniformlyOn (fun t => phT i t ∘ (A.chart j).symm) (ph i ∘ (A.chart j).symm) (𝓝[>] 0) K)
    (t₀ : ℝ) (ht₀ : 0 < t₀) :
    TendstoLocallyUniformlyOn
      (fun t x => if 0 < t ∧ t ≤ t₀ then cst + ∑ i, c i * phT i t x else cst + ∑ i, c i * ph i x)
      (fun x => cst + ∑ i, c i * ph i x) (𝓝[>] 0) U := by sorry
