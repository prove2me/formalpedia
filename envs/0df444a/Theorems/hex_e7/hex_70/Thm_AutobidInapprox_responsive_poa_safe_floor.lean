-- Prove2me | Theorems.hex_e7.hex_70.Thm_AutobidInapprox_responsive_poa_safe_floor
-- name    : AutobidInapprox.responsive_poa_safe_floor
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:34:19.422044+00:00
-- url     : https://prove2.me/theorems/e770c2ec-0e4f-5984-abf5-f3771a12c4e9
-- title:
--   Responsive sequences with safe multipliers $\ge L$ are $(2-L/M)$-approximate
-- statement:
--   Let $I$ be an instance with at least one autobidder and nonnegative values, and let $(m^{(t)},x^{(t)})_{t=1}^T$ be an $(\alpha,\beta,\mu)$-approximate responsive learning sequence (Definition 4.7). Item 2 of that definition requires every multiplier to stay above the safe multiplier: $m^{(t)}_i\ge m_{\mathrm{safe},i}$. Suppose the safe multipliers are uniformly bounded below, $m_{\mathrm{safe},i}\ge L$ for every autobidder $i$, with $L>0$. Let $\overline{\mathrm{Wel}}=\frac1T\sum_t\mathrm{Wel}(x^{(t)})$ be the average welfare. Then
--
--   $$
--   M\cdot\sup_{x^*}\mathrm{Wel}(x^*)\;\le\;(2M-L)\,\overline{\mathrm{Wel}}+(M-L)\,|N|\,\beta .
--   $$
--
--   Up to the additive RoS slack, the approximation ratio of a responsive sequence is therefore at most $2-L/M$. If every safe multiplier equals the cap ($L=M$), the sequence is welfare-optimal up to the slack. A sequence achieving the ratio $2-\epsilon$ of Theorem 4.9 must therefore involve an autobidder whose safe multiplier is at most $\epsilon M$.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.7 Items 1-2 (p. 21), Definition 4.1 (pp. 18-19), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Responsive learning sequences with a uniform safe-multiplier floor** (Definition 4.7, Item 2,
arXiv:2602.09110v1, p. 21, with the accounting of Proposition 2.6, p. 9). On an instance with at
least one autobidder and nonnegative values, let the sequence be an `(α, β, μ)`-approximate
responsive learning sequence of length `T`, and suppose every safe multiplier is at least `L > 0`:
`L ≤ m_{safe,i}` for all `i`. Then the average welfare `W` satisfies
`M · OPT ≤ (2M − L) · W + (M − L) · |N| · β`. In particular, if every `m_{safe,i}` equals the cap
`M`, the sequence is optimal up to the RoS slack. -/
theorem responsive_poa_safe_floor {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (α β μ : ℝ)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (h : I.IsResponsive T α β μ m x) (L : ℝ) (hL : 0 < L)
    (hfloor : ∀ i, L ≤ I.msafe μ i) :
    I.M * I.optAllocWelfare ≤
      (2 * I.M - L) * I.seqWelfare T x + (I.M - L) * (Fintype.card N : ℝ) * β := by
  sorry

end AutobidInapprox
