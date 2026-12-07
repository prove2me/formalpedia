-- Prove2me | Theorems.hex_f6.hex_c6.Thm_Helfgott_integral_max_inv_phi_le_book
-- name    : Helfgott.integral_max_inv_phi_le_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-07T14:35:32.133965+00:00
-- url     : https://prove2.me/theorems/f6c6a175-cdf8-56c8-8bb7-fb5a15bc12b5
-- title:
--   Tail bound for max(1,1/w) phi(w) integral
-- statement:
--   Tail bound for the Gaussian-smoothed weight phi(w) = w^2 exp(-w^2/2): for 0 < w0 <= 1, the integral over [w0, infinity) of max(1, 1/w) phi(w) is at most 1.398. The proof splits the domain at 1, bounds the near part by an explicit antiderivative, and uses the Gaussian tail integral plus a Taylor lower bound for the integral over (0,1).
-- source:
--   calr3/ternary-goldbach PhiIntegrals.lean integral_max_inv_phi_le

import Mathlib
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
open Real Set MeasureTheory Filter Topology

namespace Helfgott

theorem integral_max_inv_phi_le_book {w₀ : ℝ} (hw₀ : 0 < w₀) (hw₀1 : w₀ ≤ 1) :
    ∫ w in Ici w₀, max 1 (1 / w) * phi w ≤ 1.398 := by sorry

end Helfgott
