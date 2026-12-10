-- Prove2me | Theorems.hex_f8.hex_65.Thm_Mata2024_proposition4_3
-- name    : Mata2024.proposition4_3
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T13:23:20.925956+00:00
-- url     : https://prove2.me/theorems/f8651831-47e7-5a9a-9989-932107226693
-- title:
--   Proposition 4.3: sufficient continuation-class conditions
-- statement:
--   A continuous linear-growth family with concave nondecreasing components, slopes at most injection cost and asymptotic slopes between zero and one belongs to the continuation class. This includes the differentiable case in the source.
-- source:
--   Mata López et al. (2024), arXiv:2306.12374v2, Proposition 4.3.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Mata2024

theorem proposition4_3 {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ) (hβ : 1 < β) (f : ℝ → E → ℝ) (hf : Bspace f) :
  (∀ i, ConcaveOn ℝ (Ici 0) (fun x => f x i) ∧
      (∀ x ≥ 0, ∀ y ≥ x, 0 ≤ f y i-f x i ∧ f y i-f x i ≤ β*(y-x)) ∧
      ∃ l ∈ Icc (0 : ℝ) 1, Tendsto (rightSlope (fun x => f x i)) atTop (𝓝 l)) →
    Dspace S β f := by
  sorry

end Mata2024
