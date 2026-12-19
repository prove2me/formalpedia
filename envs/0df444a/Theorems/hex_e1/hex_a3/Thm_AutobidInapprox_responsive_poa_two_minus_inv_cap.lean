-- Prove2me | Theorems.hex_e1.hex_a3.Thm_AutobidInapprox_responsive_poa_two_minus_inv_cap
-- name    : AutobidInapprox.responsive_poa_two_minus_inv_cap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:50:20.117083+00:00
-- url     : https://prove2.me/theorems/e1a3b8bf-4bdf-53d3-bda6-82007da024bf
-- title:
--   Responsive learning sequences are $(2-1/M)$-approximations up to RoS slack
-- statement:
--   Let $I$ be an instance with at least one autobidder, nonnegative values, and multiplier cap $M$. Let $\big(m^{(t)},x^{(t)}\big)_{t=1}^T$ be an $(\alpha,\beta,\mu)$-approximate responsive learning sequence in the sense of Definition 4.7, and let $W=\frac1T\sum_t\mathrm{Wel}(x^{(t)})$ be its average welfare. Then
--
--   $$
--   M\cdot\sup_{x^*}\mathrm{Wel}(x^*)\;\le\;(2M-1)\,W+(M-1)\,|N|\,\beta .
--   $$
--
--   Theorem 4.9 shows that responsive learning sequences cannot be guaranteed to beat the factor $2e/(2e-1)$. The trivial factor that this threshold is measured against is $2$, from Proposition 2.6. This theorem shows that for any fixed multiplier cap $M$ the trivial factor is in fact $2-1/M$, up to the additive slack coming from the approximate RoS constraints.
--
--   **Formalization Note** Only the second-price sequence part of Definition 4.7 is used: Items 1–4 of Definition 4.1 with slack $\beta$. The safe-multiplier and responsiveness conditions are not needed.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.7 (p. 21), Definition 4.1 (pp. 18-19) and Proposition 2.6 (p. 9)

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Responsive learning sequences are `(2 − 1/M)`-approximations up to the slack** (Definition 4.7,
arXiv:2602.09110v1, p. 21, with the accounting of Proposition 2.6, p. 9, and the multiplier cap `M`).
On an instance with at least one autobidder and nonnegative values, every `(α, β, μ)`-approximate
responsive learning sequence of length `T` has average welfare `W` with
`M · OPT ≤ (2M − 1) · W + (M − 1) · |N| · β`. -/
theorem responsive_poa_two_minus_inv_cap {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (α β μ : ℝ)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (h : I.IsResponsive T α β μ m x) :
    I.M * I.optAllocWelfare ≤
      (2 * I.M - 1) * I.seqWelfare T x + (I.M - 1) * (Fintype.card N : ℝ) * β := by
  sorry

end AutobidInapprox
