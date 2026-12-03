-- Prove2me | Theorems.hex_fd.hex_42.Thm_Kyprianou_Ch09_stageC_result_9_10_interlace
-- name    : Kyprianou.Ch09.stageC_result_9_10_interlace
-- status  : Open
-- author  : @pageman
-- created : 2026-12-03T00:32:10.758994+00:00
-- url     : https://prove2.me/theorems/fd4292b8-88c1-53ac-883b-01ebc5855dd5
-- title:
--   Result 9.10, interlacing step: positivity of Q_n forces positivity of Q_{n-1}
-- statement:
--   The interlacing step of Theorem 9.10 of Kyprianou (2006), Chapter 9. In the full Novikov–Shiryaev model, with $Q$ the Appell family of the supremum law $Y = \bar X_{e_q}$ and $n \ge 1$: at every nonnegative point $t$ where the top polynomial is positive, the previous polynomial is positive as well,
--
--   $$Q_n(t) > 0 \ \Longrightarrow\ Q_{n-1}(t) > 0 \qquad (t \ge 0),$$
--
--   with the convention $Q_0 = 1$ when $n = 1$. This is the root-interlacing shadow of the Wiener–Hopf/Bernstein structure of the supremum law: the largest roots of consecutive Appell polynomials are ordered, and the sign packages at consecutive levels are nested. It is the pointwise input that, through the ladder $Q_n' = n Q_{n-1}$, controls the derivative of $Q_n$ on its positive set and yields the no-return property of $Q_n$.
-- source:
--   Kyprianou (2006), Chapter 9, Theorem 9.10 (printed pp. 261-263). Interlacing child in the WORMHOLE/MDL v1.1 decomposition of Kyprianou.Ch09.stageC_result_9_10_noReturn.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_interlace :
  ∀ {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (e : E → WithTop ℝ≥0)
    (jumpMeasure : Measure ℝ) (q : ℝ) (n : ℕ)
    (Q : ℕ → Polynomial ℝ)
    (hX : B1.SourceModel P X F)
    (hJump : B1.IsJumpMeasureFor P X jumpMeasure)
    (hn : 1 ≤ n) (hq : 0 < q)
    (hmoment : B1.PositiveJumpMoment jumpMeasure n)
    (hExp : B1.ExponentialHorizon ν q e)
    (hQ : B1.AppellPolynomialFamily (P.prod ν)
      (B1.expMaximum X e) n Q),
    ∀ t : ℝ, 0 ≤ t → 0 < (Q n).eval t →
      0 < (Q (n - 1)).eval t := by
  sorry

end Kyprianou.Ch09
