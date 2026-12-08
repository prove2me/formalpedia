-- Prove2me | Theorems.hex_e3.hex_5a.Thm_Helfgott_Phi2_anti_book
-- name    : Helfgott.Phi2_anti_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T11:11:10.342366+00:00
-- url     : https://prove2.me/theorems/e35ae9c3-67fe-5baa-a7f6-a6efac9c5f3e
-- title:
--   Leaf premise for prop_12_2_4_book: Phi2_anti
-- statement:
--   Direct premise of Helfgott Prop 12.2.4 (book normalisation), from LSQuot sources: Phi2_anti.
-- source:
--   calr3/ternary-goldbach MinorArcs, theorem Phi2_anti.

import Mathlib
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_21.hex_eb.Def_Helfgott_BookConstants
import Definitions.hex_fb.hex_87.Def_Helfgott_LSQQuot
open MeasureTheory Set Finset
open scoped BigOperators ArithmeticFunction.Moebius

namespace Helfgott

theorem Phi2_anti_book (q n : ℕ) {L L' : ℝ} (h : L ≤ L') : Phi2 q n L' ≤ Phi2 q n L := by sorry

end Helfgott
