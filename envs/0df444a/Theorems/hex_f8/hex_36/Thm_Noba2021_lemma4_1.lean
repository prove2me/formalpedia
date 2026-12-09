-- Prove2me | Theorems.hex_f8.hex_36.Thm_Noba2021_lemma4_1
-- name    : Noba2021.lemma4_1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T07:33:30.79888+00:00
-- url     : https://prove2.me/theorems/f8360ab3-033d-53ed-b64f-1afce13f0e19
-- title:
--   Lemma 4.1: optimisation among barriers
-- statement:
--   The selected candidate barrier maximises expected net dividends among all eligible double-barrier policies, for each real initial reserve.
-- source:
--   Noba (2021), arXiv:1908.05906, Lemma 4.1, pp. 10, 12.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Noba2021

theorem lemma4_1 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (hreg : ExitRegular M q) (β : ℝ) (hβ : 1 < β) :
  ∀ x : ℝ, ∀ a : ℝ, Eligible M a → v M q β a x ≤ v M q β (candidate M q β) x := by
  sorry

end Noba2021
