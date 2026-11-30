-- Prove2me | Theorems.hex_ef.hex_70.Thm_P2M_PositivityTheory_Xgp_sq_limit_mInt_add__1b3a3d4b8679
-- name    : P2M_PositivityTheory_Xgp_sq_limit_mInt_add__1b3a3d4b8679
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:43:59.94766+00:00
-- url     : https://prove2.me/theorems/ef70774b-1aa2-5d70-83c2-80c0ecb2966b
-- title:
--   P2 M Positivity Theory Xgp sq limit m Int add  1b3a3d4b8679: P2 M Positivity Theory Xgp sq limit m Int add  1b3a3d4b8679
-- statement:
--   The P2 M Positivity Theory Xgp sq limit m Int add  1b3a3d4b8679 construction uses the P2 M Positivity Theory Xgp sq limit m Int add  1b3a3d4b8679 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XSqLimit.lean#L182-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XSqLimit.lean#L182-L195

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_5a.hex_3b.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_ContinuousOnLogNormSec
import Definitions.hex_53.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticSystemRegularityProperties
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_f6.hex_3c.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XSqLimit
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

theorem P2M_PositivityTheory_Xgp_sq_limit_mInt_add__1b3a3d4b8679 [CompactSpace X] [T2Space X] (A : FinHolAtlas e X) (Φ : Fin e → LocPot X) {f g : X → ℝ}
    (hf : MIntegrable A Φ f) (hg : MIntegrable A Φ g) :
    mInt A Φ (fun x => f x + g x) = mInt A Φ f + mInt A Φ g := by sorry

alias «PositivityTheory».«Xgp».«sq_limit».«mInt_add'» := P2M_PositivityTheory_Xgp_sq_limit_mInt_add__1b3a3d4b8679
