-- Prove2me | Theorems.hex_fd.hex_50.Thm_Chemla2026_rates
-- name    : Chemla2026.rates
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T07:59:39.348451+00:00
-- url     : https://prove2.me/theorems/fd50e453-78f7-57cb-b907-e088bea7c543
-- title:
--   Theorem 2.2(R): rates for the grid frontier
-- statement:
--   For M = J eta (J >= 2) and eps >= 0: (h_M(2 eps) + 2 eta)/3 <= F_eta(eps); min{M, sqrt(M eps)} <= h_M(2 eps) <= 2 sqrt(2 M eps); min{M, eta + sqrt(M eps)}/3 <= F_eta(eps) <= 2 sqrt 2 min{M, eta + sqrt(M eps)}; and F_eta(eps) = M when eps >= M/2.
-- source:
--   M. Chemla, A Square-Root Revenue Shortfall in First-Price Auctions, arXiv:2612.11418v1 (2026), Theorem 2.2(R)

import Definitions.hex_b5.hex_cf.Def_Chemla2026_Defs
import Mathlib

namespace Chemla2026

theorem rates (J : ℕ) (hJ : 2 ≤ J) (η : ℝ) (hη : 0 < η) (ε : ℝ) (hε : 0 ≤ ε) :
    (hM (J * η) (2 * ε) + 2 * η) / 3 ≤ gridFrontier J η ε ∧
    min ((J : ℝ) * η) (Real.sqrt (J * η * ε)) ≤ hM (J * η) (2 * ε) ∧
    hM (J * η) (2 * ε) ≤ 2 * Real.sqrt (2 * (J * η) * ε) ∧
    min ((J : ℝ) * η) (η + Real.sqrt (J * η * ε)) / 3 ≤ gridFrontier J η ε ∧
    gridFrontier J η ε ≤ 2 * Real.sqrt 2 * min ((J : ℝ) * η) (η + Real.sqrt (J * η * ε)) ∧
    ((J : ℝ) * η / 2 ≤ ε → gridFrontier J η ε = J * η) := by sorry

end Chemla2026
