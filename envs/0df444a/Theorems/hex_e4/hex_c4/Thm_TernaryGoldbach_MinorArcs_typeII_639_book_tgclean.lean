-- Prove2me | Theorems.hex_e4.hex_c4.Thm_TernaryGoldbach_MinorArcs_typeII_639_book_tgclean
-- name    : TernaryGoldbach.MinorArcs.typeII_639_book_tgclean
-- status  : Open
-- author  : @Barry_Wu
-- created : 2026-12-14T14:17:35.770578+00:00
-- url     : https://prove2.me/theorems/e4c45ee4-08f0-5f92-bba0-c1f2f6090ab5
-- title:
--   639 tg clean
-- statement:
--   639 typeII bound on original TG family.
-- source:
--   calr3/ternary-goldbach

import Mathlib
import Definitions.hex_1c.hex_ea.Def_TG29c1
import Definitions.hex_34.hex_d8.Def_TG16_SecondNumerics
import Definitions.hex_60.hex_36.Def_TG10_TypeI
import Definitions.hex_3d.hex_61.Def_TG2_Circle
open Real
open scoped BigOperators Classical

namespace TernaryGoldbach.MinorArcs

variable [Fact TernaryGoldbach.PlattGRH] [Fact TernaryGoldbach.RamareMoebius]

theorem typeII_639_book_tgclean {α x Q : ℝ} {a k : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hcop : IsCoprime a (q : ℤ))
    (hα : |2 * α - a / q - k| ≤ 1 / (q * Q)) (hqQ : (q : ℝ) ≤ Q) (hx : 0 < x)
    {U V : ℕ} (hU : 1 ≤ U) (hV : (2000000 : ℝ) ≤ V) (hVU : (V : ℝ) ≤ x / U) :
    ‖typeII α x U V‖ ≤
      4 * (√(kap1 x U V) * (√(x ^ 2 / (8 * q) + q * x) * (2 / 3 *
        (Real.log (x / U) * √(Real.log (x / U)) - Real.log V * √(Real.log V))) +
        √2 * x * (√(Real.log V) + 1 / √(Real.log V)) / √V +
        √x * √(Real.log (x / U)) * √(x / U))) +
      8 * 1.4262 * x * √(kap1 x U V * (1 / 2 + 1 / U)) / √V := by sorry

end TernaryGoldbach.MinorArcs
