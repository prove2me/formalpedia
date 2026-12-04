-- Prove2me | Theorems.hex_67.hex_19.Thm_Nonadditivity_SMRows_equationNine_current
-- name    : Nonadditivity.SMRows.equationNine_current
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-03T18:11:16.697155+00:00
-- url     : https://prove2.me/theorems/67197928-5f33-5067-ae53-3b8d34735c6c
-- title:
--   Incompatible upper and lower information rates in bits
-- statement:
--   For the same sequence of information rates, the retained-state ceiling and the row-query lower estimate force the limit superior below $1.022$ and the limit inferior above $1.696$, in bits per coordinate. These conditional bounds are the numerical step of the contradiction in equation (9).
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/e7e394f973785591869ffb35f8f54025a2c73d06/lean/CapacityGap/SMReportedBits.lean#L36

import Mathlib.Order.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds
open Filter
open scoped Topology

theorem Nonadditivity.SMRows.equationNine_current (information : ℕ → ℝ)
    (upper : ∀ a > Real.logb 2 2.03, ∀ᶠ i in atTop, information i ≤ a)
    (lower : ∀ a < 1.175838 / Real.log 2, ∀ᶠ i in atTop, a ≤ information i) :
    limsup information atTop < 1.022 ∧ 1.696 < liminf information atTop := by sorry
