-- Prove2me | Theorems.hex_fc.hex_43.Thm_Noba2021_proposition5_2
-- name    : Noba2021.proposition5_2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T07:37:13.249701+00:00
-- url     : https://prove2.me/theorems/fc434935-7b76-53f8-ab66-b0d3344c9fc1
-- title:
--   Proposition 5.2: stochastic verification
-- statement:
--   A continuous test function of the specified density regularity and linear growth, with incremental slopes between one and the injection cost and nonpositive discounted generator at every positive reserve, majorises the optimal bail-out value at every nonnegative initial reserve.
-- source:
--   Noba (2021), arXiv:1908.05906, Proposition 5.2, p. 13.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Noba2021

theorem proposition5_2 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (β : ℝ) (hβ : 1 < β) (w d e : ℝ → ℝ) (h : Cline1 w d) (h2 : ¬ BV M → Cline2 w d e) (hs : Slopes w β) (hg : ∀ x > 0, Integrable (jumpIntegrand w d x) M.ν ∧ generator M w d e x - q*w x ≤ 0) :
  ∀ x ≥ 0, optimalValue M q β x ≤ (w x : EReal) := by
  sorry

end Noba2021
