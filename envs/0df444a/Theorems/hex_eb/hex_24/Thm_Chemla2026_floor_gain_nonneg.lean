-- Prove2me | Theorems.hex_eb.hex_24.Thm_Chemla2026_floor_gain_nonneg
-- name    : Chemla2026.floor_gain_nonneg
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T07:57:55.089513+00:00
-- url     : https://prove2.me/theorems/eb244e1d-1e9b-5f00-958d-875db990bb57
-- title:
--   Floor deviations never hurt when the floor is not above the highest bid
-- statement:
--   If the floor r is at most the highest bid index and at most the bidder's own cap, raising the bidder's bid to max(bid, r) does not lower its payoff.
-- source:
--   M. Chemla, A Square-Root Revenue Shortfall in First-Price Auctions, arXiv:2612.11418v1 (2026), Proof of Theorem 2.1

import Definitions.hex_b5.hex_cf.Def_Chemla2026_Defs
import Mathlib

namespace Chemla2026

theorem floor_gain_nonneg {N : ℕ} {c : Fin N → ℕ} (η : ℝ) (hη : 0 ≤ η) (b : Profile c)
    (i : Fin N) (r : ℕ) (hrc : r ≤ c i) (hrt : r ≤ topIdx b) :
    0 ≤ payoff η (Function.update b i (floorMap (c i) r (b i))) i - payoff η b i := by sorry

end Chemla2026
