-- Prove2me | Theorems.hex_fe.hex_1a.Thm_RecoveryStorage3SUM_Tradeoff_attempts_fail
-- name    : RecoveryStorage3SUM.Tradeoff.attempts_fail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:09:37.655042+00:00
-- url     : https://prove2.me/theorems/fe1a0d7e-e098-50ea-a029-3f638ff545ed
-- title:
--   Independent preprocessing attempts all fail with probability $\le q^A$
-- statement:
--   Retry step of the preprocessing loop (paragraph after Lemma 4.3), p.11.
--
--   The preprocessing of Algorithm 1 repeats independent attempts until one passes the load check. By Lemma 4.3, Markov's inequality, and a union bound over the $K$ partitions, each attempt fails with probability $q=O(1/\log n)$. Let $F_1,\dots,F_A$ be the measurable failure events of $A$ attempts, mutually independent, with $\Pr[F_j]\le q$ for every $j$. Then
--
--   $$\Pr\Bigl[\bigcap_{j=1}^{A}F_j\Bigr]\le q^{A}.$$
--
--   With $A=\log n$ attempts and $q=O(1/\log n)$, the loop therefore succeeds with high probability.
--
--   **Formalization Note** Mutual independence is Mathlib's `iIndepSet`; the probability is `μ.real`.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, paragraph after Lemma 4.3, p.11; Algorithm 1 retry loop

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

open MeasureTheory ProbabilityTheory

/-- After Lemma 4.3, p.11: the preprocessing loop of Algorithm 1 repeats independent attempts; if
each attempt fails with probability at most `q` (`q = O(1/log n)` by the load check and a union
bound over the `K` partitions), then all `A` attempts fail with probability at most `q^A`. -/
theorem attempts_fail {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ) (F : Fin A → Set Ω) (hmeas : ∀ j, MeasurableSet (F j)) (hind : iIndepSet F μ) (q : ℝ)
    (hF : ∀ j, μ.real (F j) ≤ q) :
    μ.real (⋂ j, F j) ≤ q ^ A := by sorry

end RecoveryStorage3SUM.Tradeoff
