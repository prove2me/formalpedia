-- Prove2me | Theorems.hex_ec.hex_c3.Thm_LogUtilityMarketMaker_lemma_A_4
-- name    : LogUtilityMarketMaker.lemma_A_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:31:33.082268+00:00
-- url     : https://prove2.me/theorems/ecc3783f-0b3e-5d11-9070-3ffd1fd4f6c8
-- title:
--   Lemma A.4 (corrected: $U$ index $\max\{i+1-c,0\}$) — $U\le 2^{c+1}L$ for the bin weights
-- statement:
--   Let $w$ be positive weights on $2^n$ outcomes ordered so that $w(\omega_j)\ge w(\omega_{j+1})$, and $b_i=w(\omega_{2^i})$. For every $c\in\mathbb N$, with
--   $$L=b_0+\sum_{i=0}^{n-1}b_{\min\{i+2,n\}}2^i,\qquad U=b_0+\sum_{i=0}^{n-1}b_{\max\{i+1-c,0\}}2^i,$$
--   we have $U\le 2^{c+1}L$. As printed, with $U=b_0+\sum_{i}b_{\max\{i-c,0\}}2^i$, the inequality is false (see the first difference).
--
--   Differences from the source:
--   - correction: U = b₀ + Σ_{i=0}^{n−1} b_{max{i−c,0}} 2^i → U = b₀ + Σ_{i=0}^{n−1} b_{max{i+1−c,0}} 2^i; reason: the printed form is false: n = 5, c = 2, b₀ = b₁ = b₂ = 1, b₃ = b₄ = b₅ = 2⁻²⁰ give U ≈ 32 > 8L ≈ 16; Algorithm 5 line 11 weights M_{i+1} by 2^i and Lemma A.3 bounds M_{i+1} by b_{max{i+1−c,0}}, exactly as A.1 gives A.2's U′, so the printed index dropped the +1 (its L, with min{i+1+1,n}, keeps it)
--   - generalization: c ≥ 2 (the surrounding Lemmas A.1, A.3) → every c ∈ ℕ; reason: the corrected inequality holds for all c ≥ 0; c ≥ 2 is a special case
--   - encoding: b_{min{i+1+1,n}}, max{i+1−c,0}, the ordering ω₁, …, ω_{2ⁿ} → b_{min (i+2) n}, the natural-number subtraction i + 1 − c, an equivalence Fin (2ⁿ) ≃ Ω along which w is antitone; reason: same values: truncated subtraction is max{·,0}
-- source:
--   Papireddygari, Wang, Waggoner and Pennock, Efficiency of Constant Log Utility Market Makers, arXiv:2510.12952v1, Lemma A.4, PDF p. 10

import Mathlib
import Definitions.hex_7f.hex_61.Def_LogUtilityMarketMaker_SortedWeights

namespace LogUtilityMarketMaker

open Finset

/-- arXiv:2510.12952v1, Lemma A.4 (PDF p. 10), corrected: for positive weights sorted
nonincreasingly along `ω₁, …, ω_{2ⁿ}` and `b_i = w(ω_{2^i})`, every `c ∈ ℕ` satisfies
`U ≤ 2^{c+1} L`, where `L = b₀ + Σ_{i=0}^{n−1} b_{min{i+2,n}} 2^i` and
`U = b₀ + Σ_{i=0}^{n−1} b_{max{i+1−c,0}} 2^i`. The natural-number subtraction `i + 1 - c` is
`max{i + 1 − c, 0}`. (The printed `U` has `b_{max{i−c,0}}`; that version is false.) -/
theorem lemma_A_4 {Ω : Type*} (n c : ℕ) (w : Ω → ℝ) (hw : ∀ ω, 0 < w ω) (e : Fin (2 ^ n) ≃ Ω)
    (hsorted : Antitone (w ∘ e)) :
    binWeight w e 0 + ∑ i ∈ range n, binWeight w e (i + 1 - c) * 2 ^ i ≤
      2 ^ (c + 1) *
        (binWeight w e 0 + ∑ i ∈ range n, binWeight w e (min (i + 2) n) * 2 ^ i) := by sorry

end LogUtilityMarketMaker
