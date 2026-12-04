-- Prove2me | Theorems.hex_df.hex_7a.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2
-- status  : Open
-- author  : @pageman
-- created : 2026-12-03T12:35:50.996135+00:00
-- url     : https://prove2.me/theorems/df7a0326-883d-5a95-a527-d012389d051b
-- title:
--   Result 9.10, Wiener-Hopf build N2' (repaired): Bernstein's representation theorem
-- statement:
--   Repaired version (v2) of node N2 of the Wiener–Hopf build behind Theorem 9.10 of Kyprianou (2006), Chapter 9: Bernstein's representation theorem, as a standalone statement of pure analysis. The original N2 (bernsteinRepresentation) was DISPROVED at Gate 0 (submission 5bbc5591): its hypothesis was the bare sign pattern $(-1)^k f^{(k)}(x) \ge 0$, which a step function satisfies vacuously because `iteratedDeriv` returns the junk value $0$ wherever the derivative does not exist. This repair changes exactly that one hypothesis: complete monotonicity is now the platform's guarded predicate `StochasticOrders.LaplaceTransform.CompletelyMonotone f`, which bundles $C^\infty$ smoothness with the sign pattern, excluding the step countermodel. The conclusion is unchanged: there is a positive measure $\sigma$ on $[0, \infty)$ with $$f(x) = \int_0^\infty e^{-xt} \, \sigma(dt), \qquad x > 0.$$ Neither Mathlib (rev 0df444a) nor the platform currently contains this theorem. Classical routes are Bernstein-polynomial approximation with Helly selection, or Widder inversion. The node is independent of all probability and is reusable wherever a Laplace representation is needed.
-- source:
--   Bernstein's theorem on completely monotone functions; repaired node N2' of the WORMHOLE/MDL v1.1 decomposition of stageC_result_9_10_whBernsteinMoments_rep (Kyprianou 2006, Ch. 9, Thm 9.10); repair of the Gate-0-disproved 8270b5d9, specified 2026-12-03, published at Paul's word 2026-12-03.

import Mathlib
import Definitions.hex_42.hex_7b.Def_StochasticOrders_LaplaceTransform_CompletelyMonotone
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2 :
  ∀ f : ℝ → ℝ,
    StochasticOrders.LaplaceTransform.CompletelyMonotone f →
    ∃ σ : Measure ℝ, σ (Set.Iic 0) = 0 ∧
      ∀ x : ℝ, 0 < x → f x = ∫ t in Set.Ici (0 : ℝ), Real.exp (-x * t) ∂σ := by
  sorry

end Kyprianou.Ch09
