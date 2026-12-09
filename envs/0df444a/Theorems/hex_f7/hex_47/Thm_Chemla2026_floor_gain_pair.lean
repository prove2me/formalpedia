-- Prove2me | Theorems.hex_f7.hex_47.Thm_Chemla2026_floor_gain_pair
-- name    : Chemla2026.floor_gain_pair
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T07:57:42.784853+00:00
-- url     : https://prove2.me/theorems/f7474117-efaf-52bd-b0ab-58c826cf6506
-- title:
--   Pointwise gain of a common floor for two bidders
-- statement:
--   If the highest bid index H is below a floor r <= m and both bidders i, j can bid up to m, then raising both bids to the floor r gains, in total, at least (2 (m - r) - (m - H)) eta.
-- source:
--   M. Chemla, A Square-Root Revenue Shortfall in First-Price Auctions, arXiv:2612.11418v1 (2026), Proof of Theorem 2.1

import Definitions.hex_b5.hex_cf.Def_Chemla2026_Defs
import Mathlib

namespace Chemla2026

theorem floor_gain_pair {N : ℕ} {c : Fin N → ℕ} [NeZero N] (η : ℝ) (hη : 0 ≤ η) (b : Profile c)
    (i j : Fin N) (hij : i ≠ j) (m r : ℕ) (hmi : m ≤ c i) (hmj : m ≤ c j) (hrm : r ≤ m)
    (hrt : topIdx b < r) :
    (2 * ((m : ℝ) - r) - ((m : ℝ) - topIdx b)) * η ≤
      (payoff η (Function.update b i (floorMap (c i) r (b i))) i - payoff η b i) +
      (payoff η (Function.update b j (floorMap (c j) r (b j))) j - payoff η b j) := by sorry

end Chemla2026
