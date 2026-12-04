-- Prove2me | Theorems.hex_fa.hex_7a.Thm_P2M_ChowFormHeightComparison__CF_C_euc_injective_e8fad26a90e1
-- name    : P2M_ChowFormHeightComparison__CF_C_euc_injective_e8fad26a90e1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T18:51:10.245478+00:00
-- url     : https://prove2.me/theorems/fa7aff39-74ad-5c4c-8bed-194d86667ed0
-- title:
--   P2 M Chow Form Height Comparison  CF C euc injective e8fad26a90e1: P2 M Chow Form Height Comparison  CF C euc injective e8fad26a90e1
-- statement:
--   The P2 M Chow Form Height Comparison  CF C euc injective e8fad26a90e1 construction uses the P2 M Chow Form Height Comparison  CF C euc injective e8fad26a90e1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/DifferentiableOnSheet.lean#L42-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/DifferentiableOnSheet.lean#L42-L43

import Definitions.hex_97.hex_68.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_IntegralBallPow
import Definitions.hex_43.hex_0a.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_EvaluationGenEqZero
import Definitions.hex_db.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_ConeBall
import Definitions.hex_85.hex_f5.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_AApproxE
import Definitions.hex_b1.hex_60.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_DifferentiableOnSheet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier
open MeasureTheory Set Filter Topology Matrix GlobalTheory.ChartGlue
open ReciprocityTheory.L2DbarEstimates (V cHess)
open GroundTheory.Heights₂.Heights (HermNorm coneBall)
open scoped ENNReal ContDiff
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.C
variable {R : Type} [CommRing R] {m e : ℕ}

theorem P2M_ChowFormHeightComparison__CF_C_euc_injective_e8fad26a90e1 (h : HermNorm m) : Function.Injective (euc h) := by sorry

alias «ChowFormHeightComparison₂».«CF».«C».«euc_injective» := P2M_ChowFormHeightComparison__CF_C_euc_injective_e8fad26a90e1
