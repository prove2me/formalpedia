-- Prove2me | Theorems.hex_f6.hex_7d.Thm_RecoveryStorage3SUM_Tradeoff_sample_hits_factorial_moment
-- name    : RecoveryStorage3SUM.Tradeoff.sample_hits_factorial_moment
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:16:22.930254+00:00
-- url     : https://prove2.me/theorems/f67df3fa-5eba-546a-9cd6-c8009aabc75d
-- title:
--   Lemma 4.1: $\mathbb E\binom{|R\cap W|}k=\binom mk\binom wk/\binom Nk$ (counting form)
-- statement:
--   All binomial (factorial) moments of the number of witnesses in the random sample of Lemma 4.1 (p.10), in counting form.
--
--   Let $W\subseteq U$ be finite sets with $|U|=N$ and $|W|=w$, and let $m,k\in\mathbb N$. For an $m$-element subset $R\subseteq U$ put $X(R)=|R\cap W|$. Then
--
--   $$\binom Nk\sum_{R\subseteq U,\ |R|=m}\binom{X(R)}{k}\;=\;\binom mk\binom wk\binom Nm .$$
--
--   Equivalently, for a uniformly random $m$-subset $R$, $\mathbb E\binom Xk=\binom mk\binom wk\big/\binom Nk$, i.e. $\mathbb E[X(X-1)\cdots(X-k+1)]=\dfrac{(m)_k\,(w)_k}{(N)_k}$ with falling factorials $(x)_k$. These moments determine the hypergeometric distribution of the number of sampled witnesses of a heavy value $c$ in Lemma 4.1 ($N=n$, $w=\mathrm{count}(c)$, $m=|R|$). The cases $k=1$ and $k=2$ give its mean and variance.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, Lemma 4.1 (random sample R, heavy values c), p.10; factorial moments of the hypergeometric number of sampled witnesses

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- All binomial moments of the number of witnesses in the sample `R` of Lemma 4.1 (p.10), in
counting form: for `W ⊆ U`, `m`-subsets `R` of `U` and every `k`,
`(∑_R C(|R ∩ W|, k)) · C(|U|, k) = C(m, k) · C(|W|, k) · C(|U|, m)`, i.e.
`E[C(X, k)] = C(m, k) C(w, k) / C(N, k)` for the hypergeometric count `X = |R ∩ W|`. -/
theorem sample_hits_factorial_moment {α : Type} [DecidableEq α] (U W : Finset α) (hW : W ⊆ U)
    (m k : ℕ) :
    (∑ R ∈ U.powersetCard m, (R ∩ W).card.choose k) * U.card.choose k =
      m.choose k * W.card.choose k * U.card.choose m := by sorry

end RecoveryStorage3SUM.Tradeoff
