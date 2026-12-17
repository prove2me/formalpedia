-- Prove2me | Theorems.hex_ff.hex_b6.Thm_GlobalTheory_ChernCalc_graded_weight
-- name    : GlobalTheory.ChernCalc.graded_weight
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:59:10.937558+00:00
-- url     : https://prove2.me/theorems/ffb6aa5f-4cac-5557-9fc4-52c145694ede
-- title:
--   Chern Calc: graded weight
-- statement:
--   The Chern Calc construction uses the graded weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagGradedMetricsWeightsOnLineBundles.lean#L18-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagGradedMetricsWeightsOnLineBundles.lean#L18-L99

import Mathlib
import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_08.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFrameEventuallyFrameNearComplexPoint
import Definitions.hex_8c.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFullFlagFrameChangeDiagonalUnitsStatement
import Definitions.hex_f8.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlaggedBundleMetricGradedWeightFrameIndependentStatement
import Definitions.hex_d9.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexPointsSmoothAtLogUnitAddGradedLengthStatement
import Definitions.hex_3b.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormGradedLengthSubLogUnitNormSqStatement
import Definitions.hex_b7.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagGradedMetricsWeightsOnLineBundles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.ChernCalc
open scoped Matrix ContDiff ComplexOrder
set_option autoImplicit false
open GlobalTheory GlobalTheory.ChernCalc

theorem GlobalTheory.ChernCalc.graded_weight : ∀ (F : Type) [Field F] (σ : F →+* ℂ) (X : Var F) (ι : Type) [Finite ι] (m : ι → ℕ)
    (E : Fr (ratOf X) m m) (H : Mat m X.Fn → CxPts X.str σ → Mat m ℂ) (gr : Root m → X.Dv), IsGraded E gr →
    IsMetricFr E H → ∀ x : Root m, ∃ (L : LB X.X) (r : L.ι → X.Fnˣ) (ψ : Weight X.str σ L),
      Presents (gr x) L r ∧ ψ.IsCInf ∧ c1W ψ = grF E H x := by sorry
