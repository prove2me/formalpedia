-- Prove2me | Theorems.hex_fc.hex_4f.Thm_AutobidInapprox_equilibrium_reserve_unsold
-- name    : AutobidInapprox.equilibrium_reserve_unsold
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T13:49:07.301119+00:00
-- url     : https://prove2.me/theorems/fc4fc0ae-b26c-5459-a8d6-82d60352b666
-- title:
--   With reserve prices an equilibrium may sell nothing: $\mathrm{Wel}=0<1=\mathrm{OPT}$
-- statement:
--   This example shows that, with reserve prices, an autobidding equilibrium may leave items unsold.
--
--   **Claim.** For every cap $M\ge1$ consider the valid instance with one autobidder, one item of value $1$, no signals, and reserve price $2M$ on the item. It has an autobidding equilibrium in which the item is not allocated. This equilibrium has welfare $0$, while the optimal welfare is $1$.
--
--   Consequently, for equilibria with reserve prices, no price-of-anarchy bound of the form $\mathrm{OPT}\le c\cdot\mathrm{Wel}(x)$ can hold without further assumptions. Price-of-anarchy bounds with reserves therefore assume that every item is fully allocated. The reserve price of Remark 2.2 enters the equilibrium through Item 4 of Definition 2.1: an item may stay (partly) unsold only if every top bidder bids at most its reserve.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 2.1 (p. 8), Item 4, with the reserve prices of Remark 2.2 (p. 8)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **With reserve prices an equilibrium may leave items unsold** (Definition 2.1, p. 8, with the
reserve prices of Remark 2.2, of arXiv:2602.09110v1). For every cap `M ≥ 1` there is a valid
instance with one autobidder, one item of value `1`, no signals and reserve price `2M`, and an
autobidding equilibrium in which the item is not allocated: its welfare is `0` while the optimal
welfare is `1`. Hence no price-of-anarchy bound of the form `OPT ≤ c · Wel(x)` holds for equilibria
with reserve prices unless every item is sold. -/
theorem equilibrium_reserve_unsold (M : ℝ) (hM : 1 ≤ M) :
    ∃ (I : Instance (Fin 1) (Fin 1)) (m : Fin 1 → ℝ) (x : Fin 1 → Fin 1 → ℝ),
      I.M = M ∧ I.Valid ∧ (∀ i j, I.signal i j = 0) ∧ I.IsEquilibrium m x ∧
      I.welfare x = 0 ∧ I.optAllocWelfare = 1 := by
  sorry

end AutobidInapprox
