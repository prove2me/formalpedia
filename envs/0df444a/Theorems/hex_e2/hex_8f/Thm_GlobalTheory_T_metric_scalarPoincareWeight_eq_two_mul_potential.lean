-- Prove2me | Theorems.hex_e2.hex_8f.Thm_GlobalTheory_T_metric_scalarPoincareWeight_eq_two_mul_potential
-- name    : GlobalTheory.T.metric_scalarPoincareWeight_eq_two_mul_potential
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:38:07.308498+00:00
-- url     : https://prove2.me/theorems/e28fa9c3-5cf0-54e9-9e47-df79e435777e
-- title:
--   T: metric scalar Poincare Weight eq two mul potential
-- statement:
--   The T construction uses the metric scalar Poincare Weight eq two mul potential property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MetricScalarPoincareWeightEqTwoMulPotentialStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MetricScalarPoincareWeightEqTwoMulPotentialStatement.lean#L7-L8

import Mathlib
import Definitions.hex_cd.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricScalarPoincareWeightEqTwoMulPotential
import Mathlib
import Definitions.hex_e3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QSPow
import Definitions.hex_6d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricScalarPoincareWeightEqTwoMulPotentialStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst GlobalTheory.ScalarPoin MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.metric_scalarPoincareWeight_eq_two_mul_potential : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (x0 : Frame X.Ψ r), IsOrth X x0 → ∀ (k : ℕ) (z : ReciprocityTheory.L2DbarEstimates.V (nd X)), z ∈ OmF X x0 → phla X (laS X k) (cpt X x0 z) = 2 * (k : ℝ) * rhF X x0 z := by sorry
