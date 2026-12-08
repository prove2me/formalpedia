-- Prove2me | Theorems.hex_f0.hex_1e.Thm_Helfgott_expSum_continuous_book
-- name    : Helfgott.expSum_continuous_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-08T12:49:55.488561+00:00
-- url     : https://prove2.me/theorems/f01e5910-f5fd-5045-b150-7f82f9cc6985
-- title:
--   Continuity of the exponential sum expSum (book form)
-- statement:
--   系数满足 ∑‖a n‖ < ∞ 时，指数和 expSum a : AddCircle 1 → ℂ 连续（各项连续且被 ‖a n‖ 一致控制，用连续和的 Weierstrass 判别法）。
-- source:
--   calr3/ternary-goldbach: TernaryGoldbach/CircleMethod.lean (expSum 定义) + Mathlib continuous_tsum

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_1a.hex_0c.Def_Helfgott_LargeSieveArcs
import Definitions.hex_a9.hex_00.Def_Helfgott_LargeSieveFarc
open MeasureTheory Set Finset
open scoped BigOperators

namespace Helfgott

theorem expSum_continuous_book {a : ℕ → ℂ} (ha : Summable fun n => ‖a n‖) :
    Continuous (expSum a) := by
  sorry

end Helfgott
