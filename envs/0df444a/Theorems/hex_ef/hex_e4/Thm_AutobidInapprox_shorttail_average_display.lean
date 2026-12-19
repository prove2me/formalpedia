-- Prove2me | Theorems.hex_ef.hex_e4.Thm_AutobidInapprox_shorttail_average_display
-- name    : AutobidInapprox.shorttail_average_display
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:27:49.562729+00:00
-- url     : https://prove2.me/theorems/efe4d693-2504-537e-b3ff-176a75565bd8
-- title:
--   Short-tail display in the proof of Theorem 4.9 with averaged slack $(1+\epsilon)(\alpha+1/T)$
-- statement:
--   This is the short-tail step in the proof of Theorem 4.9, with the additive slack written in a form consistent with the time averages.
--
--   **Setting.** Fix a clause autobidder $C$. Let $x^{(\tau)}\in[0,1]$ be the fraction of the incumbent clause item won by $C$ in round $\tau$, and $p^{(\tau)}\ge0$ the price $C$ pays for its clause item. Let $t_1=t_0+1$ be the first round of the final interval in which $r^{(\tau)}_C\ge1+s$. By the choice of $t_1$, inequality (20) holds on the first $t_0$ rounds:
--   $$
--   (1+\epsilon)t_0 + \frac{1+\epsilon}{M}\sum_{\tau=1}^{t_0}x^{(\tau)} < (1+s)\Big(\sum_{\tau=1}^{t_0}p^{(\tau)} + (1+\epsilon)\sum_{\tau=1}^{t_0}x^{(\tau)}\Big).
--   $$
--
--   **Statement.** Let $\epsilon,s\ge0$, $T\ge1$, $t_0\le T$ and $(1+\epsilon)/M\le(1+s)(1+\epsilon)$. If the tail is short, $T-t_1\le\alpha T$, then
--   $$
--   (1+\epsilon) + \frac{1+\epsilon}{M}\cdot\frac1T\sum_{\tau=1}^{T}x^{(\tau)} < (1+s)\Big(\frac1T\sum_{\tau=1}^{T}p^{(\tau)} + (1+\epsilon)\frac1T\sum_{\tau=1}^{T}x^{(\tau)}\Big) + (1+\epsilon)\Big(\alpha+\frac1T\Big).
--   $$
--
--   The source (p. 35) states this display with additive slack $2\alpha T$. Since every other term is a time average, the slack should also be averaged; the correct slack is $(1+\epsilon)(\alpha+1/T)$, which is at most $2\alpha$ for $\epsilon\le1$ and $T\ge1/\alpha$. The source's justifying display, with "$-(1+\epsilon)\sum x$" inside the parentheses, should read "$+(1+\epsilon)\sum x$". With these corrections the short-tail case of (19) follows as the source intends.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proof of Theorem 4.9 (pp. 35-36): inequality (20) and the short-tail displays following it

import Mathlib

noncomputable section

namespace AutobidInapprox

/-- **Short-tail display in the proof of Theorem 4.9, corrected** (arXiv:2602.09110v1, p. 35-36:
"If `T − t₁ ≤ αT` ... Specifically, `(1+ε) + (1+ε)/M · (1/T)Σ x < (1+s)((1/T)Σ p + (1+ε)(1/T)Σ x)
+ 2αT`"). Rounds `1, …, t₀` precede `t₁ = t₀ + 1`. If (20) holds on the first `t₀` rounds, the
tail is short (`T − t₀ − 1 ≤ αT`) and `(1+ε)/M ≤ (1+s)(1+ε)`, then the time-averaged form of (20)
holds over all `T` rounds with additive slack `(1+ε)(α + 1/T)`. -/
theorem shorttail_average_display (ε s M α : ℝ) (t₀ T : ℕ) (x p : ℕ → ℝ) (hT1 : 1 ≤ T)
    (hT : t₀ ≤ T) (hx0 : ∀ τ ∈ Finset.Icc 1 T, 0 ≤ x τ) (hp : ∀ τ ∈ Finset.Icc 1 T, 0 ≤ p τ)
    (hε : 0 ≤ ε) (hs : 0 ≤ s) (hM : (1 + ε) / M ≤ (1 + s) * (1 + ε))
    (h20 : (1 + ε) * t₀ + (1 + ε) / M * ∑ τ ∈ Finset.Icc 1 t₀, x τ <
      (1 + s) * (∑ τ ∈ Finset.Icc 1 t₀, p τ + (1 + ε) * ∑ τ ∈ Finset.Icc 1 t₀, x τ))
    (hshort : (T : ℝ) - t₀ - 1 ≤ α * T) :
    (1 + ε) + (1 + ε) / M * ((1 / (T : ℝ)) * ∑ τ ∈ Finset.Icc 1 T, x τ) <
      (1 + s) * ((1 / (T : ℝ)) * ∑ τ ∈ Finset.Icc 1 T, p τ +
        (1 + ε) * ((1 / (T : ℝ)) * ∑ τ ∈ Finset.Icc 1 T, x τ)) + (1 + ε) * (α + 1 / T) := by
  sorry

end AutobidInapprox
