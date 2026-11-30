-- Prove2me | Theorems.hex_df.hex_47.Thm_SortingCounterexamples_Optimal_LB_nk_bound
-- name    : SortingCounterexamples.Optimal.LB.nk_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:44:37.457912+00:00
-- url     : https://prove2.me/theorems/df4738ea-dd18-5e5b-9ccf-802538625d98
-- title:
--   Randomized learners need $(n+1)(k+1)/2$ expected queries with $k$ lies
-- statement:
--   For every $n\ge2$, $k\ge0$ and every randomized proper learner $(L_\omega)_{\omega\in\Omega}$ on a probability space $(\Omega,\mu)$ there are a fixed target ranking $\sigma$ and an oracle $O$ that returns at most $k$ untruthful counterexamples against every sequence of queries such that
--   $$\mathbb E_{\omega\sim\mu}\bigl[Q(L_\omega,O)\bigr]\ \ge\ \frac{(n+1)(k+1)}2 .$$
--
--   This is the $\Omega(nk)$ term of Theorem 4.5 of the source, inequality (7): the target is obtained by breaking the Condorcet cycle $0\to1\to\dots\to n-1\to0$ at a uniformly random edge, and the oracle answers with violated cycle edges.
--
--   **Formalization Note** This is an auxiliary lemma of the mission's decomposition, stated in the mission's own definitions (`Def_SortingCounterexamples_Optimal_Protocol`, `Def_SortingCounterexamples_Optimal_WeightedUpdate`).
-- source:
--   N. Alon, S. Moran, S. Moran, Sorting from Counterexamples, STOC 2027 submission #549, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/549.pdf, Theorem 4.5, second part of the proof ($\Omega(nk)$ term, inequality (7))

import Mathlib
import Definitions.hex_96.hex_6b.Def_SortingCounterexamples_Optimal_Protocol

open MeasureTheory
open scoped ENNReal

namespace SortingCounterexamples.Optimal

/-- The `Ω(n k)` term of Theorem 4.5 (Condorcet cycle): for every randomized learner there is a
fixed target and an oracle with at most `k` lies forcing at least `(n+1)(k+1)/2` expected
queries. -/
theorem LB.nk_bound : ∀ n : ℕ, 2 ≤ n → ∀ k : ℕ,
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (L : Ω → DetLearner n), IsRandomizedLearner L →
      ∃ (σ : Ranking n) (O : Oracle n), Admissible O σ k ∧
        ((n + 1) * (k + 1) / 2 : ℝ≥0∞) ≤ ∫⁻ ω, ((queries (L ω) O : ℕ∞) : ℝ≥0∞) ∂μ := by sorry

end SortingCounterexamples.Optimal
