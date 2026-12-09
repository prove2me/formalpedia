-- Prove2me | Theorems.hex_df.hex_de.Thm_Noba2021_barrier_perturbation
-- name    : Noba2021.barrier_perturbation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T07:32:56.119478+00:00
-- url     : https://prove2.me/theorems/dfde2280-7aa7-549d-ad61-30b48e7ede4f
-- title:
--   Appendix A: comparison of distinct upper barriers
-- statement:
--   For two eligible barriers with the same input and initial reserve, the larger-barrier controlled reserve exceeds the smaller-barrier reserve by between zero and the difference in barriers. The differences of the smaller minus larger dividend and injection regulators are nondecreasing.
-- source:
--   Noba (2021), arXiv:1908.05906, Appendix A, equations (A.1)–(A.18).

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Noba2021

theorem barrier_perturbation {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (a b x : ℝ) (ha : Eligible M a) (hab : a < b) :
  let π := barrier M a x;
    let ρ := barrier M b x;
    ∀ᵐ ω ∂P,
      Monotone (fun t => π.L t ω - ρ.L t ω) ∧
      Monotone (fun t => π.R t ω - ρ.R t ω) ∧
      ∀ t : ℝ≥0, 0 ≤ reserve M x ρ t ω - reserve M x π t ω ∧
        reserve M x ρ t ω - reserve M x π t ω ≤ b-a := by
  sorry

end Noba2021
