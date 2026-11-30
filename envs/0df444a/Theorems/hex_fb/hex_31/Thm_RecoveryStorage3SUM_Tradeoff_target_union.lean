-- Prove2me | Theorems.hex_fb.hex_31.Thm_RecoveryStorage3SUM_Tradeoff_target_union
-- name    : RecoveryStorage3SUM.Tradeoff.target_union
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:25:47.431538+00:00
-- url     : https://prove2.me/theorems/fb314dcc-7dcd-52fc-a2df-70692448952d
-- title:
--   Union bound over $n^{a}$ targets: failure $\le n^{-d}$
-- statement:
--   Union bound over the possible targets, in the proofs of Lemma 4.4 (p.11) and Corollary 4.11 (p.13).
--
--   The guarantees of Section 4 are first proved for a fixed target $c$ and then extended to all $n^{O(1)}$ possible targets by a union bound. Let $n>0$, let $T$ be the set of possible targets with $|T|\le n^{a}$, and for $c\in T$ let $\mathrm{Fail}_c$ be the event that the guarantee fails for $c$. If $\Pr[\mathrm{Fail}_c]\le n^{-(a+d)}$ for every $c\in T$, then
--
--   $$\Pr\Bigl[\bigcup_{c\in T}\mathrm{Fail}_c\Bigr]\le n^{-d}.$$
--
--   So a per-target failure probability that is smaller than any fixed polynomial yields a guarantee for all targets simultaneously with high probability.
--
--   **Formalization Note** Targets are integers, the probability is `μ.real`, and powers are real powers.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, proof of Lemma 4.4 (union bound over the n^{O(1)} possible targets), p.11; Corollary 4.11, p.13

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

open MeasureTheory

/-- Lemma 4.4 and Corollary 4.11, pp.11, 13: a union bound over the `n^{O(1)}` possible targets.
If there are at most `n^a` targets and each fails with probability at most `n^{-(a+d)}`, then some
target fails with probability at most `n^{-d}`. -/
theorem target_union {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Tg : Finset ℤ) (Fail : ℤ → Set Ω) (n a d : ℝ) (hn : 0 < n)
    (hT : (Tg.card : ℝ) ≤ n ^ a) (hF : ∀ c ∈ Tg, μ.real (Fail c) ≤ n ^ (-(a + d))) :
    μ.real (⋃ c ∈ Tg, Fail c) ≤ n ^ (-d) := by sorry

end RecoveryStorage3SUM.Tradeoff
