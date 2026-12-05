-- Prove2me | Theorems.hex_23.hex_4a.Thm_Nonadditivity_DeterministicCatalogue_query_rejection_cost
-- name    : Nonadditivity.DeterministicCatalogue.query_rejection_cost
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:03:23.611584+00:00
-- url     : https://prove2.me/theorems/234a9456-914a-50a6-b51b-f9c680cdd92d
-- title:
--   Round the rejection cost at the largest allowed restoration probability
-- statement:
--   Round the rejection cost at the largest allowed restoration probability.
--   Raising the base-two exponential to the 56th power makes the check rational.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/QueryRejectionBound.lean#L6-L24

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

theorem Nonadditivity.DeterministicCatalogue.query_rejection_cost {t W e : ℝ} (ht : t ≤ 15/336) (hW : 0 ≤ t*W)
    (scale : t*W ≤ 0.501*15/Real.log 2) (noise : e ≤ 0.000028) :
    1.07*t*W*((1-(2:ℝ)^(-6*t)+e)/2) ≤ 0.985 := by sorry
