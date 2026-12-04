-- Prove2me | Theorems.hex_fd.hex_ea.Thm_PiPower_extendedExponent_eq_real
-- name    : PiPower.extendedExponent_eq_real
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T08:38:05.646963+00:00
-- url     : https://prove2.me/theorems/fdeab736-66b2-5564-89b8-677605636bed
-- title:
--   Agreement of the real and extended restricted exponents
-- statement:
--   For a positive base, if the set of restricted approximation exponents of $x$ is bounded above, its supremum in the extended real line is the image of its real supremum.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchPiOrbitLog.lean#L142-L157

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
open Filter
open scoped Topology BigOperators
open PiNormality PiPower

theorem PiPower.extendedExponent_eq_real {x : ℝ} {b : ℕ} (hb : 0 < b)
    (hbdd : BddAbove (PiNormality.RestrictedExponent.approximationExponents b x)) :
    extendedExponent b x = (PiNormality.RestrictedExponent.exponent b x : EReal) := by sorry
