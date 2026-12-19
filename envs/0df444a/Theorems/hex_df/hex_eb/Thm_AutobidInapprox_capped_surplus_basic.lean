-- Prove2me | Theorems.hex_df.hex_eb.Thm_AutobidInapprox_capped_surplus_basic
-- name    : AutobidInapprox.capped_surplus_basic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T12:08:32.388327+00:00
-- url     : https://prove2.me/theorems/dfeb6111-85e8-55b8-894e-d6fb94528af6
-- title:
--   $\mathrm{Wel}-\mathrm{Rev}=\mathrm{cs}$ and $0\le\mathrm{cs}\le\mathrm{Wel}$ at equilibrium
-- statement:
--   This result records three basic facts about the surplus that autobidders at the multiplier cap retain in an autobidding equilibrium.
--
--   **Setting.** Let $(m,x)$ be an autobidding equilibrium (Definition 2.1) of an arbitrary instance with cap $M$; reserve prices and signals are allowed. Let $p_{ij}$ be the price paid by autobidder $i$ on item $j$, and let
--
--   $$
--   \mathrm{cs}=\sum_{i:\,m_i=M}\sum_jx_{ij}(v_{ij}-p_{ij})
--   $$
--
--   be the total surplus of the autobidders at the cap.
--
--   **Claim.**
--
--   1. $\mathrm{Wel}(x)-\mathrm{Rev}(m,x)=\mathrm{cs}$;
--   2. $\mathrm{cs}\ge0$;
--   3. $\mathrm{cs}\le\mathrm{Wel}(x)$.
--
--   The identity in (1) says that the entire gap between welfare and revenue is held by the autobidders at the cap. Every autobidder below the cap spends exactly its value (maximal pacing). Many refinements of the price-of-anarchy bounds follow by substituting this identity.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 Items 2, 4 and 5 (p. 8)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Welfare, revenue and the surplus of the capped autobidders** (Definition 2.1, Items 4-5, p. 8,
of arXiv:2602.09110v1). In every autobidding equilibrium `(m, x)`, of any instance (reserve prices and
signals allowed), writing `p_{ij}` for the price paid by `i` on item `j` and
`cs = Σ_{i : m_i = M} Σ_j x_{ij} (v_{ij} - p_{ij})` for the total surplus of the autobidders at the cap:
1. `Wel(x) - Rev(m, x) = cs` (every autobidder below the cap has a binding RoS constraint);
2. `0 ≤ cs` (RoS constraints of the capped autobidders);
3. `cs ≤ Wel(x)` (prices are nonnegative). -/
theorem capped_surplus_basic {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ) (x : N → S → ℝ)
    (heq : I.IsEquilibrium m x) :
    I.welfare x - I.revenue m x = ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) ∧
    0 ≤ ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) ∧
    ∑ i, (if m i = I.M then ∑ j, x i j * (I.val i j - I.price m i j) else 0) ≤ I.welfare x := by
  sorry

end AutobidInapprox
