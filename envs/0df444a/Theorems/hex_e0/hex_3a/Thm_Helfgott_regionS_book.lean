-- Prove2me | Theorems.hex_e0.hex_3a.Thm_Helfgott_regionS_book
-- name    : Helfgott.regionS_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T11:11:03.739167+00:00
-- url     : https://prove2.me/theorems/e03a5e57-9d92-5404-9ab5-1b01ff3eea97
-- title:
--   Leaf premise for prop_12_2_4_book: regionS
-- statement:
--   Direct premise of Helfgott Prop 12.2.4 (book normalisation), from LSQuot sources: regionS.
-- source:
--   calr3/ternary-goldbach MinorArcs, theorem regionS.

import Mathlib
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_21.hex_eb.Def_Helfgott_BookConstants
import Definitions.hex_fb.hex_87.Def_Helfgott_LSQQuot
open MeasureTheory Set Finset
open scoped BigOperators ArithmeticFunction.Moebius

namespace Helfgott

theorem regionS_book {Q Q₀ : ℝ} (hQ : 20000 * Q₀ ≤ Q) (hQ₀ : 1e5 ≤ Q₀)
    (hρ : Real.log Q₀ ≤ 0.6 * Real.log Q) {q : ℕ} (hq : 1 ≤ q) {s : ℝ} (hs : 1 ≤ s)
    (hR : 1 ≤ Q₀ / (s * q)) {c' : ℝ} (hc' : 0 < c') (hlq : 3 ≤ Real.log q)
    (hcc : Real.exp Real.eulerMascheroniConstant * Real.log c' +
      2.50637 / Real.log (Real.log q) ≤ 0.86)
    (hh : Real.log q + 1.039 * (Q₀ / (s * q)) ≤ c' * ((q : ℝ) * (Q₀ / (s * q))) ^ ((2 : ℝ) / 9)) :
    Gq q (Q₀ / (s * q)) ≤ (Real.log Q₀ + 1.36) / (Real.log Q + cE) * Gq q (Q / (s * q)) := by sorry

end Helfgott
