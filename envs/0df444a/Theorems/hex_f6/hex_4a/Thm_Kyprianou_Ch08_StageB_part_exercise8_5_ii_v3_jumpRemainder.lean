-- Prove2me | Theorems.hex_f6.hex_4a.Thm_Kyprianou_Ch08_StageB_part_exercise8_5_ii_v3_jumpRemainder
-- name    : Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3_jumpRemainder
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-03T11:23:22.087923+00:00
-- url     : https://prove2.me/theorems/f64aae4a-8fa0-5bb7-8e41-a020c5d87210
-- title:
--   Kyprianou Chapter 8, Exercise 8.5(ii) v3: jump remainder is o(beta^2)
-- statement:
--   For a Levy measure $\nu$ on the negative half-line, the compensated jump integral $\int_{(-\infty,0)} (e^{\beta y} - 1 - \beta y \mathbf{1}_{(-1,0)}(y))\,\nu(dy)$ is $o(\beta^2)$ as $\beta \to \infty$: the small-jump part is dominated by $y^2/2$ and the large-jump part is $O(1)$. This gives $\psi(\beta)/\beta^2 \to \sigma^2/2$ in the unbounded-variation clauses of Exercise 8.5(ii) v3.
-- source:
--   Kyprianou, Fluctuations of Levy Processes with Applications (2nd ed.), Chapter 8, Exercise 8.5(ii); Tauberian step (Hardy-Littlewood / Karamata) for scale functions.

import Mathlib
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace Kyprianou.Ch08.StageB

theorem part_exercise8_5_ii_v3_jumpRemainder :
    ∀ (ν : Measure ℝ),
  ν (Set.Ici (0 : ℝ)) = 0 →
  (∫⁻ y : ℝ, ENNReal.ofReal (min 1 (y ^ 2)) ∂ν) < ⊤ →
  Tendsto
    (fun β : ℝ => (∫ y in Set.Iio (0 : ℝ),
      (Real.exp (β * y) - 1 - (if -1 < y then β * y else 0)) ∂ν) / β ^ 2)
    atTop (𝓝 0) := by
  sorry

end Kyprianou.Ch08.StageB
