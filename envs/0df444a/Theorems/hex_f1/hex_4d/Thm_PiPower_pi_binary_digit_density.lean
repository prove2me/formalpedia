-- Prove2me | Theorems.hex_f1.hex_4d.Thm_PiPower_pi_binary_digit_density
-- name    : PiPower.pi_binary_digit_density
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:00:12.720408+00:00
-- url     : https://prove2.me/theorems/f14dcb09-b695-554d-beb9-472af97fa1e9
-- title:
--   Both binary digits of pi have superlogarithmic counts
-- statement:
--   For either binary digit, the number of its occurrences among the first $N$ fractional binary digits of $\pi$, divided by $\log N$, tends to infinity.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/Main.lean#L117-L127

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
open Filter
open scoped Topology BigOperators
open PiNormality PiPower

theorem PiPower.pi_binary_digit_density (d : Fin 2) :
    Tendsto (fun n : ℕ =>
      (((Finset.range n).filter fun k => fractionalDigit Real.pi 2 k = d.val).card : ℝ) /
        Real.log n) atTop atTop := by sorry
