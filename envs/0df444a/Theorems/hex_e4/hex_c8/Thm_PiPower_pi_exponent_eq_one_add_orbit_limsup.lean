-- Prove2me | Theorems.hex_e4.hex_c8.Thm_PiPower_pi_exponent_eq_one_add_orbit_limsup
-- name    : PiPower.pi_exponent_eq_one_add_orbit_limsup
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:00:15.007947+00:00
-- url     : https://prove2.me/theorems/e4c87087-762c-58e2-9b3d-087e41e489a7
-- title:
--   The restricted exponent of pi expressed by its orbit
-- statement:
--   The real base-$b$ irrationality exponent of $\pi$ equals one plus the limit superior of the normalized negative logarithm of the distance from $b^n\pi$ to the nearest integer, for every integer $b\ge2$.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchPiOrbitLog.lean#L57-L63

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
open Filter
open scoped Topology BigOperators
open PiNormality PiPower

theorem PiPower.pi_exponent_eq_one_add_orbit_limsup (b : ℕ) (hb : 2 ≤ b) :
    PiNormality.RestrictedExponent.exponent b Real.pi =
      1 + limsup (fun n : ℕ => -Real.log (nearestIntegerDistance ((b : ℝ) ^ n * Real.pi)) /
        ((n : ℝ) * Real.log b)) atTop := by sorry
