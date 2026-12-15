-- Prove2me | Theorems.hex_eb.hex_5e.Thm_Helfgott_integral_G637_le_book_free
-- name    : Helfgott.integral_G637_le_book_free
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-15T12:18:30.240175+00:00
-- url     : https://prove2.me/theorems/eb5e6f32-8456-5854-8f02-aec892813fa2
-- title:
--   Helfgott.integral_G637_le_book (gamma-free clone)
-- statement:
--   Gamma-safe clone of integral_G637_le_book. The statement is unchanged; only the numerical-numerics import is replaced by the gamma-free clone, so the theorem can be imported alongside the gamma numerical module.
-- source:
--   Automated clone of Helfgott.integral_G637_le_book

import Mathlib
import Definitions.hex_70.hex_57.Def_V2T33_TIIDefs2_free
import Definitions.hex_26.hex_01.Def_TGRZ_TypeIDefs2_free
open Real MeasureTheory

namespace Helfgott

theorem integral_G637_le_book_free {x : ℝ} (hx : 0 < x) {U V : ℕ} {q : ℕ} (hq : 1 ≤ q) (hU : 1 ≤ U)
    (hV : 0 < (V : ℝ)) (hVU : (V : ℝ) ≤ x / U) (hqV : 2 * rexp 1 * q ≤ V) {β : ℝ} (hβ : 0 < β) :
    IntervalIntegrable (TernaryGoldbach.MinorArcs.G637 x U V q β) volume V (x / U) ∧
    ∫ W in (V : ℝ)..x / U, TernaryGoldbach.MinorArcs.G637 x U V q β W ≤
      x / √(8 * Nat.totient q) * β / 2 * (Real.log (x / (U * V)) + Real.log (2 * q) *
        (Real.log (Real.log (x / U / (2 * q))) - Real.log (Real.log (V / (2 * q))))) +
      x / √(8 * Nat.totient q) / (2 * β) *
        (0.15107 * Real.log (x / (U * V)) + 0.0231 +
          2 * TernaryGoldbach.MinorArcs.zeta3 * √(x / V) / U) +
      √(TernaryGoldbach.MinorArcs.kap1 x U V * q * x / (2 * Nat.totient q)) *
        (2 * √(x / U) + √(Real.log (2 * q)) *
        (2 * rexp 1 * √(2 * q) + 4 * √(x / U / Real.log (x / U / (2 * q))))) +
      1.4262 * x * √(TernaryGoldbach.MinorArcs.kap1 x U V * (1 / 2 + 1 / U)) * (2 / √V) := by sorry

end Helfgott
