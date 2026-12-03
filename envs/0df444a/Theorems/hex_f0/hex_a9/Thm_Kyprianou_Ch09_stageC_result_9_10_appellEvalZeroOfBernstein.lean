-- Prove2me | Theorems.hex_f0.hex_a9.Thm_Kyprianou_Ch09_stageC_result_9_10_appellEvalZeroOfBernstein
-- name    : Kyprianou.Ch09.stageC_result_9_10_appellEvalZeroOfBernstein
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-03T00:32:10.83697+00:00
-- url     : https://prove2.me/theorems/f0a96a7b-cf42-53cf-9bac-bd3f9c2ab40f
-- title:
--   Result 9.10, algebraic step: a Bernstein moment law forces the Appell sign at zero
-- statement:
--   The algebraic step of Theorem 9.10 of Kyprianou (2006), Chapter 9, with all probability-specific structure replaced by one moment hypothesis. Let $Q$ be an Appell polynomial family for a real random variable $Y$ on a probability space: $Q_0 = 1$, the ladder $Q_{k+1}' = (k+1) Q_k$, and the centring $\int Q_k(Y) \, d\mu = 0$ for $1 \le k \le n$. Suppose the moments of $Y$ have the Bernstein (mixture-of-exponentials) form: there is a measure $\rho$ on $[0, \infty)$ of mass at most $1$ with $\int Y^j \, d\mu = j! \int_0^\infty t^j \rho(dt)$ for $1 \le j \le n$. Then
--
--   $$Q_n(0) \le 0.$$
--
--   The proof is generating-function algebra: Taylor expansion of $Q_k$ at $0$ and the centring conditions give a triangular recursion for the constants $Q_k(0)$ in terms of the moments of $Y$, and under the Bernstein form the recursion solves to a nonpositive value — for a single exponential law one gets $Q_1(0) = -t$ and $Q_k(0) = 0$ for $k \ge 2$, and for a genuine mixture the defect is a sum of negative square terms. No Lévy structure is used; the Lévy input is entirely contained in the companion Wiener–Hopf child that supplies the Bernstein hypothesis for the supremum law.
-- source:
--   Kyprianou (2006), Chapter 9, Theorem 9.10 (printed pp. 261-263); Appell polynomial algebra of Definition 9.5. Algebraic assembly child in the WORMHOLE/MDL v1.1 decomposition of Kyprianou.Ch09.stageC_result_9_10_evalZero.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_appellEvalZeroOfBernstein :
  ∀ {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (n : ℕ) (Q : ℕ → Polynomial ℝ)
    (hn : 1 ≤ n)
    (hQ : B1.AppellPolynomialFamily μ Y n Q)
    (hBern : ∃ ρ : Measure ℝ, ρ (Set.Ici 0) ≤ 1 ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ n →
        IntegrableOn (fun t : ℝ => t ^ j) (Set.Ici 0) ρ) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ n →
        Integrable (fun ω => (Y ω) ^ j) μ) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ n →
        (∫ ω, (Y ω) ^ j ∂μ) =
          (Nat.factorial j : ℝ) * ∫ t in Set.Ici (0 : ℝ), t ^ j ∂ρ)),
    (Q n).eval 0 ≤ 0 := by
  sorry

end Kyprianou.Ch09
