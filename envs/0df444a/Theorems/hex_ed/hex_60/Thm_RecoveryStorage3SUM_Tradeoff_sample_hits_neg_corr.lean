-- Prove2me | Theorems.hex_ed.hex_60.Thm_RecoveryStorage3SUM_Tradeoff_sample_hits_neg_corr
-- name    : RecoveryStorage3SUM.Tradeoff.sample_hits_neg_corr
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:43:06.052411+00:00
-- url     : https://prove2.me/theorems/ed602dc1-35bc-529c-b596-7ebb3e517ee2
-- title:
--   Lemma 4.1: $\mathbb E[|R\cap W||R\cap W'|]\le\mathbb E|R\cap W|\,\mathbb E|R\cap W'|$ (disjoint $W,W'$)
-- statement:
--   Negative correlation of the numbers of sampled witnesses of two values with disjoint witness sets, for the random sample of Lemma 4.1 (p.10).
--
--   Let $W,W'\subseteq U$ be disjoint finite sets with $|U|=N\ge2$, and let $m\le N$. For a uniformly random $m$-element subset $R\subseteq U$, the counts $X=|R\cap W|$ and $X'=|R\cap W'|$ satisfy
--
--   $$\mathbb E[X\,X']\ \le\ \mathbb E[X]\cdot\mathbb E[X'] ,$$
--
--   where expectations are averages over the $\binom Nm$ subsets. In Lemma 4.1 the sample $R$ marks a value $c$ by containing one of its $\mathrm{count}(c)$ witnesses. For two values whose witness sets are disjoint, the numbers of sampled witnesses are negatively correlated, as is typical for sampling without replacement.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, Lemma 4.1 (uniformly random sample R of size |R|), p.10; negative correlation of hypergeometric counts for disjoint witness sets

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Negative correlation of the numbers of sampled witnesses of two values with disjoint witness
sets (Lemma 4.1, p.10): for disjoint `W, W' ⊆ U` with `|U| ≥ 2` and `m ≤ |U|`, a uniformly random
`m`-subset `R` of `U` satisfies `E[|R ∩ W| |R ∩ W'|] ≤ E|R ∩ W| · E|R ∩ W'|`. -/
theorem sample_hits_neg_corr {α : Type} [DecidableEq α] (U W W' : Finset α) (hW : W ⊆ U)
    (hW' : W' ⊆ U) (hd : Disjoint W W') (m : ℕ) (hm : m ≤ U.card) (hN : 2 ≤ U.card) :
    (∑ R ∈ U.powersetCard m, ((R ∩ W).card : ℝ) * (R ∩ W').card) / (U.card.choose m : ℝ) ≤
      ((∑ R ∈ U.powersetCard m, ((R ∩ W).card : ℝ)) / (U.card.choose m : ℝ)) *
        ((∑ R ∈ U.powersetCard m, ((R ∩ W').card : ℝ)) / (U.card.choose m : ℝ)) := by sorry

end RecoveryStorage3SUM.Tradeoff
