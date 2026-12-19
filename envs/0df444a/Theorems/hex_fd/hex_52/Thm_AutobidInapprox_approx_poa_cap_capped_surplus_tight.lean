-- Prove2me | Theorems.hex_fd.hex_52.Thm_AutobidInapprox_approx_poa_cap_capped_surplus_tight
-- name    : AutobidInapprox.approx_poa_cap_capped_surplus_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:11:08.30379+00:00
-- url     : https://prove2.me/theorems/fd52adaa-21a6-59bc-aa2f-db793af8d7cb
-- title:
--   Tightness of the approximate capped-surplus bound $M\,\mathrm{Wel}(y)+(M-1+\beta)\mathrm{cs}\le(2M-1+\beta)\mathrm{Wel}(x)+\beta(M-1+\beta)\mathrm{nc}$
-- statement:
--   This result shows that the capped-surplus price-of-anarchy bound for $\beta$-approximate autobidding equilibria (Definition 2.5),
--
--   $$
--   M\cdot\mathrm{Wel}(y)+(M-1+\beta)\,\mathrm{cs}\le(2M-1+\beta)\,\mathrm{Wel}(x)+\beta(M-1+\beta)\,\mathrm{nc},
--   $$
--
--   is tight. Here $\mathrm{cs}=\sum_{i:\,m_i=M}\sum_jx_{ij}(v_{ij}-h_{ij})$ and $\mathrm{nc}=\sum_{i:\,m_i\ne M}\sum_jx_{ij}h_{ij}$, with $h$ the highest competing bid.
--
--   **Claim.** For every cap $M\ge1$ and every $\beta\in[0,1)$ there is a valid instance without reserve prices, with two autobidders and two items, together with a $\beta$-approximate autobidding equilibrium $(m,x)$ and an allocation $y$, such that
--
--   $$
--   \mathrm{Wel}(x)=(1-\beta)M,\qquad\mathrm{Wel}(y)=(2-\beta)M-(1-\beta),\qquad\mathrm{cs}=-\beta M,\qquad\mathrm{nc}=0,
--   $$
--
--   and the bound above holds with equality.
--
--   Note that the capped surplus is negative: an approximate equilibrium lets a capped autobidder overspend by a $\beta$-fraction, and the bound accounts for this exactly.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.5 (p. 8), Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The capped-surplus bound for approximate equilibria is tight** (Definition 2.5, p. 8, and the
argument of Proposition 2.6, p. 9, with its proof in Section A.1, p. 26, of arXiv:2602.09110v1). For
every cap `M ≥ 1` and `β ∈ [0, 1)` there is a valid no-reserve instance with two autobidders and two
items, a `β`-approximate autobidding equilibrium `x` and an allocation `y` with
`Wel(x) = (1 - β) M`, `Wel(y) = (2 - β) M - (1 - β)`, capped surplus `cs = -βM` and uncapped
payments `nc = 0`, so that
`M · Wel(y) + (M - 1 + β) · cs = (2M - 1 + β) · Wel(x) + β (M - 1 + β) · nc`. -/
theorem approx_poa_cap_capped_surplus_tight (M β : ℝ) (hM : 1 ≤ M) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : Fin 2 → ℝ) (x y : Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsApproxEquilibrium β m x ∧ IsAllocation y ∧
      I.welfare x = (1 - β) * M ∧ I.welfare y = (2 - β) * M - (1 - β) ∧
      ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.highestOther m i j) else 0) = -(β * M) ∧
      ∑ i, (if m i = I.M then 0 else ∑ j, x i j * I.highestOther m i j) = 0 ∧
      I.M * I.welfare y + (I.M - 1 + β) * ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.highestOther m i j) else 0) =
        (2 * I.M - 1 + β) * I.welfare x + β * (I.M - 1 + β) * ∑ i, (if m i = I.M then 0 else ∑ j, x i j * I.highestOther m i j) := by
  sorry

end AutobidInapprox
