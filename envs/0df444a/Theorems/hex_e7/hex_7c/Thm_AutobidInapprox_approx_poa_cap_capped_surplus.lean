-- Prove2me | Theorems.hex_e7.hex_7c.Thm_AutobidInapprox_approx_poa_cap_capped_surplus
-- name    : AutobidInapprox.approx_poa_cap_capped_surplus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:20:34.263534+00:00
-- url     : https://prove2.me/theorems/e77cd587-8397-5f8a-a479-6b3aa6e255e7
-- title:
--   Approximate equilibria: $M\,\mathrm{Wel}(y)+(M-1+\beta)\,\mathrm{cs}\le(2M-1+\beta)\mathrm{Wel}(x)+\beta(M-1+\beta)\,\mathrm{nc}$
-- statement:
--   This is the approximate-equilibrium version of the cap-dependent price-of-anarchy bound refined by the surplus of the capped autobidders.
--
--   **Setting.** Consider a valid instance without reserve prices, with cap $M\ge1$ and at least one autobidder. Let $(m,x)$ be a $\beta$-approximate autobidding equilibrium (Definition 2.5) with $0\le\beta\le1$, and let $y$ be any allocation. Write $h_{ij}$ for the highest competing bid faced by autobidder $i$ on item $j$, and define:
--
--   1. the surplus of the autobidders at the cap, $\displaystyle \mathrm{cs}=\sum_{i:\,m_i=M}\sum_j x_{ij}\,(v_{ij}-h_{ij})$;
--   2. the payments of the other autobidders, $\displaystyle \mathrm{nc}=\sum_{i:\,m_i\ne M}\sum_j x_{ij}\,h_{ij}$.
--
--   **Claim.**
--
--   $$
--   M\cdot\mathrm{Wel}(y)+(M-1+\beta)\,\mathrm{cs}\;\le\;(2M-1+\beta)\,\mathrm{Wel}(x)+\beta\,(M-1+\beta)\,\mathrm{nc}.
--   $$
--
--   At $\beta=0$ this is the exact bound $M\cdot\mathrm{OPT}+(M-1)\,\mathrm{cs}\le(2M-1)\,\mathrm{Wel}(x)$. Since $\mathrm{cs}\ge0$ and $\mathrm{nc}\le\mathrm{Rev}\le\mathrm{Wel}(x)/(1-\beta)$, it degrades gracefully as $\beta$ grows. The result quantifies how much of the $2-1/M$ price-of-anarchy slack the capped autobidders' surplus absorbs, for equilibria computed only approximately.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.5 (p. 8), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Cap-dependent price of anarchy with the capped surplus, for approximate equilibria**
(Definition 2.5, p. 8, and the argument of Proposition 2.6, p. 9, with its proof in Section A.1,
p. 26, of arXiv:2602.09110v1). Let `(m, x)` be a `β`-approximate autobidding equilibrium with
`0 ≤ β ≤ 1` on a valid instance without reserve prices, and let `y` be any allocation. Write
`cs = Σ_{i : m_i = M} Σ_j x_{ij} (v_{ij} - h_{ij})` for the surplus of the capped autobidders and
`nc = Σ_{i : m_i ≠ M} Σ_j x_{ij} h_{ij}` for the payments of the others (`h` = highest competing
bid). Then
`M · Wel(y) + (M - 1 + β) · cs ≤ (2M - 1 + β) · Wel(x) + β (M - 1 + β) · nc`.
At `β = 0` this is the exact bound `M · OPT + (M - 1) · cs ≤ (2M - 1) · Wel(x)`. -/
theorem approx_poa_cap_capped_surplus {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (hNR : I.NoReserve) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (m : N → ℝ) (x y : N → S → ℝ) (heq : I.IsApproxEquilibrium β m x) (hy : IsAllocation y) :
    I.M * I.welfare y +
      (I.M - 1 + β) *
        ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.highestOther m i j) else 0) ≤
      (2 * I.M - 1 + β) * I.welfare x +
        β * (I.M - 1 + β) *
          ∑ i, (if m i = I.M then 0 else ∑ j, x i j * I.highestOther m i j) := by
  sorry

end AutobidInapprox
