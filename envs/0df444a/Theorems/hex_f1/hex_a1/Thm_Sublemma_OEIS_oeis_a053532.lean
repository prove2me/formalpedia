-- Prove2me | Theorems.hex_f1.hex_a1.Thm_Sublemma_OEIS_oeis_a053532
-- name    : Sublemma.OEIS.oeis_a053532
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:40.243612+00:00
-- url     : https://prove2.me/theorems/f1a18af3-5ff2-539f-aee1-189425202963
-- title:
--   Sublemma.OEIS.oeis_a053532
-- statement:
--   Source: https://oeis.org/A053532
--   Source text: https://github.com/oeis/oeisdata/blob/main/seq/A053/A053532.seq
--   Credit: @Heart-galaxy
--
--   The source presents Mathar's recurrence as a conjecture (July 6, 2020),
--   without a recorded proof status. The independent defining EGF is
--   (1-x)^(-1/2)*exp(-x/2-x^2/4-x^3/6). Its half-power factor is the exact
--   central-binomial series Y below. The polynomial P is the same exponent,
--   written as -x*(6+3x+2x^2)/12. Offset zero gives the full range n>=4.
-- source:
--   https://oeis.org/A053532

import Mathlib
import Definitions.hex_de.hex_08.Def_Sublemma_Rem_oeis_a053532

set_option autoImplicit false

open Problem
open PowerSeries

namespace Sublemma.OEIS
theorem oeis_a053532 : ∀ n : ℕ, 4 ≤ n →
    2*a n+2*(-(n:ℚ)+1)*a (n-1)-((n:ℚ)-1)*((n:ℚ)-2)*((n:ℚ)-3)*a (n-4)=0 := by sorry
end Sublemma.OEIS
