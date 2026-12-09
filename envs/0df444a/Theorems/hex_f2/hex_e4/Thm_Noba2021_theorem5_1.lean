-- Prove2me | Theorems.hex_f2.hex_e4.Thm_Noba2021_theorem5_1
-- name    : Noba2021.theorem5_1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T07:37:25.023695+00:00
-- url     : https://prove2.me/theorems/f2e4333d-2a55-5a13-b0c2-de906369745e
-- title:
--   Theorem 5.1: optimality of double-barrier strategy
-- statement:
--   Under the paper's nonmonotone finite-first-moment and exit-density assumptions, the selected double-barrier strategy is admissible and achieves the optimal value over all admissible dividend and injection policies for every real initial reserve.
-- source:
--   Noba (2021), arXiv:1908.05906, Theorem 5.1, p. 13 and proof p. 22.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Noba2021

theorem theorem5_1 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (hreg : ExitRegular M q) (β : ℝ) (hβ : 1 < β) :
  let a := candidate M q β;
    Eligible M a ∧ ∀ x : ℝ,
      Admissible M q x (barrier M a x) ∧
      value P q β (barrier M a x) = (v M q β a x : EReal) ∧
      optimalValue M q β x = value P q β (barrier M a x) := by
  sorry

end Noba2021
