-- Prove2me | Theorems.hex_f6.hex_c8.Thm_RecoveryStorage3SUM_Tradeoff_class_markov
-- name    : RecoveryStorage3SUM.Tradeoff.class_markov
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:41:02.499368+00:00
-- url     : https://prove2.me/theorems/f6c8f6e8-6753-5dba-9f84-a378711a0e4c
-- title:
--   Lemma 4.6: Markov bound $O(1/\log^4 n)$ on the other-sum part of $|M_r|$
-- statement:
--   Markov step in the proof of Lemma 4.6 (class size bound), p.12.
--
--   Fix a target $c$ and a run, and write $r=c\bmod p$. Let $Y\ge0$ be the number of pairs of $M_r$ whose sum is an unmarked value $s\ne c$. An unmarked $s\ne c$ contributes $\mathrm{count}(s)$ pairs, and only when $s\equiv c\pmod p$, which by Lemma 2.2 happens with probability $O(1/(n^{2-\delta}\log^2 n))$. Since $\sum_s\mathrm{count}(s)\le n^2$, this gives $\mathbb E[Y]\le\kappa\,n^{\delta}/\log^2 n$ for a constant $\kappa$. For $n>1$, Markov's inequality then gives
--
--   $$\Pr\bigl[Y\ge n^{\delta}\log^2 n\bigr]\le\frac{\kappa}{\log^4 n}.$$
--
--   Combined with the at most $n^{\delta}\log^2 n$ pairs summing to $c$ itself, this gives $|M_r|\le2n^{\delta}\log^2 n$ except with probability $O(1/\log^4 n)$.
--
--   **Formalization Note** $(\Omega,\mu)$ is the run's probability space and the probability is `μ.real`; $\log$ is the natural logarithm.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.2, proof of Lemma 4.6, pp.12

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

open MeasureTheory

/-- Proof of Lemma 4.6, p.12: the contribution `Y` of unmarked values `s ≠ c` to `|M_r|` has
expectation `O(n^δ / log² n)`; by Markov's inequality it reaches `n^δ log² n` with probability at
most `O(1 / log⁴ n)`. -/
theorem class_markov {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY0 : ∀ ω, 0 ≤ Y ω) (hYi : Integrable Y μ) (n δ κ : ℝ) (hn : 1 < n)
    (hE : ∫ ω, Y ω ∂μ ≤ κ * n ^ δ / Real.log n ^ 2) :
    μ.real {ω | n ^ δ * Real.log n ^ 2 ≤ Y ω} ≤ κ / Real.log n ^ 4 := by sorry

end RecoveryStorage3SUM.Tradeoff
