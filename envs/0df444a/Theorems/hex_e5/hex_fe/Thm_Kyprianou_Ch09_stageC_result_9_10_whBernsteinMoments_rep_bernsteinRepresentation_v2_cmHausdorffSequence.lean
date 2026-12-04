-- Prove2me | Theorems.hex_e5.hex_fe.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_cmHausdorffSequence
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_cmHausdorffSequence
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-03T12:43:47.042784+00:00
-- url     : https://prove2.me/theorems/e5fe03d2-eb9a-5df7-ac1f-92411a25263d
-- title:
--   Result 9.10, Bernstein build B1: a CM function yields a Hausdorff moment sequence
-- statement:
--   Node B1 of the Hausdorff route to Bernstein's representation theorem (repaired node N2'). If $f$ is completely monotone on $(0,\infty)$ in the platform's guarded sense ($C^\infty$ plus the sign pattern $(-1)^k f^{(k)} \ge 0$), then the sequence $a_k = f(k+1)$ satisfies the Hausdorff complete-monotonicity conditions: for all $j, k \ge 0$, $$\sum_{i=0}^{j} (-1)^i \binom{j}{i} f(k+1+i) \ge 0.$$ The proof is one induction: the sum for $j+1$ is the sum for $j$ at $x$ minus at $x+1$, which by the fundamental theorem of calculus is the integral over $[0,1]$ of the same sum for $-f'$, and $-f'$ is again completely monotone. Pure real analysis; no probability.
-- source:
--   Kyprianou (2006), Chapter 9, Theorem 9.10 context; WORMHOLE/MDL v1.1 R3/N3 decomposition of stageC_result_9_10_whBernsteinMoments_rep_cmDensity and of the repaired Bernstein node N2', 2026-12-03.

import Mathlib
import Definitions.hex_42.hex_7b.Def_StochasticOrders_LaplaceTransform_CompletelyMonotone
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_cmHausdorffSequence :
  ∀ f : ℝ → ℝ,
    StochasticOrders.LaplaceTransform.CompletelyMonotone f →
    ∀ j k : ℕ, 0 ≤ ∑ i ∈ Finset.range (j + 1), (-1 : ℝ) ^ i * (j.choose i : ℝ) * f (k + 1 + i) := by
  sorry

end Kyprianou.Ch09
