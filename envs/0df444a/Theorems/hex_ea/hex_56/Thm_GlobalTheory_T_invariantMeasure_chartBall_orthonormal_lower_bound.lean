-- Prove2me | Theorems.hex_ea.hex_56.Thm_GlobalTheory_T_invariantMeasure_chartBall_orthonormal_lower_bound
-- name    : GlobalTheory.T.invariantMeasure_chartBall_orthonormal_lower_bound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:35:16.750273+00:00
-- url     : https://prove2.me/theorems/ea5606d9-6573-5ea2-8c01-4cb36047ac44
-- title:
--   T: invariant Measure chart Ball orthonormal lower bound
-- statement:
--   The T construction uses the invariant Measure chart Ball orthonormal lower bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantMeasureChartBallOrthonormalLowerBoundStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantMeasureChartBallOrthonormalLowerBoundStatement.lean#L9-L10

import Mathlib
import Definitions.hex_10.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantMeasureChartBallOrthonormalLowerBound
import Mathlib
import Definitions.hex_55.hex_18.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KronHolPsiStatementHolds
import Definitions.hex_50.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfI
import Definitions.hex_1c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantMeasureChartBallOrthonormalLowerBoundStatement
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory
open scoped ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.invariantMeasure_chartBall_orthonormal_lower_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : ReciprocityTheory.ChartRestriction.G.FD.Data E r) (x : ReciprocityTheory.ChartRestriction.G.FD.Frame X.Ψ r), 0 < X.p0 → X.p0 < r → ReciprocityTheory.ChartRestriction.G.AR.Up.IsOrth X x → ENNReal.ofReal (Real.exp (-(C * ((X.Ψ.card : ℝ) * r) ^ 8))) ≤ ReciprocityTheory.ChartRestriction.G.AR.Up.muF X x (Metric.ball (0 : ReciprocityTheory.L2DbarEstimates.V (ReciprocityTheory.ChartRestriction.G.AR.Inst.nd X)) (1 / (100 * (r : ℝ) ^ 2)) ∩ ReciprocityTheory.ChartRestriction.G.AR.Up.OmF X x) := by sorry
