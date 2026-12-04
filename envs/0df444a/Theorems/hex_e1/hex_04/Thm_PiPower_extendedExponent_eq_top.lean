-- Prove2me | Theorems.hex_e1.hex_04.Thm_PiPower_extendedExponent_eq_top
-- name    : PiPower.extendedExponent_eq_top
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T08:33:56.728544+00:00
-- url     : https://prove2.me/theorems/e1040d22-a149-5fc6-a1e6-e13f09110005
-- title:
--   Unbounded approximation exponents give an infinite extended exponent
-- statement:
--   If the set of approximation exponents achievable at powers of a fixed base is unbounded above, the extended restricted exponent is positive infinity.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchPiOrbitLog.lean#L159-L169

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
open Filter
open scoped Topology BigOperators
open PiNormality PiPower

theorem PiPower.extendedExponent_eq_top {x : ℝ} {b : ℕ}
    (hbdd : ¬ BddAbove (PiNormality.RestrictedExponent.approximationExponents b x)) :
    extendedExponent b x = ⊤ := by sorry
