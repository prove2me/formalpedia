-- Prove2me | Theorems.hex_f1.hex_fa.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_RationalInterval_contains_mul
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval.contains_mul
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-14T22:56:53.455564+00:00
-- url     : https://prove2.me/theorems/f1fab07a-301f-59c4-8c74-a3a118899f53
-- title:
--   Rational interval multiplication contains products
-- statement:
--   For any valid rational intervals I and J and any real numbers x in I and y in J, the product x*y lies in I.mul J, whose endpoints are the minimum and maximum of the four corner products. The numbers and endpoints may have either sign.
-- source:
--   Ezzeri Esa, unpublished Hlawka diagonal source at commit a44077beaa7eaa4529303f6802523f7c8b4b4755; port target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Source path HlawkaSchatten/AboveExponent/Checks/Intervals.lean; Git blob b96ec66c9942a2d7b4f9fddd49ee7b1e7871520b; SHA-256 71115acc97870113f178c8df34650df07e647bfcef97e50a0ae5700240a4d6e9. Source declarations: HlawkaSchatten.AboveExponent.Checks.Intervals::private::HlawkaSchatten.AboveExponent.Checks.RationalInterval.constant_mul_bounds, HlawkaSchatten.AboveExponent.Checks.Intervals::private::HlawkaSchatten.AboveExponent.Checks.RationalInterval.rectangle_mul_bounds, HlawkaSchatten.AboveExponent.Checks.RationalInterval.contains_mul. Namespace added under HlawkaDiagonal_v1; source types and arithmetic/proof retained.

import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.NormNum

open HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval

theorem HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval.contains_mul {I J : RatBounds} {x y : ℝ} (_hI : Valid I) (_hJ : Valid J)
    (hx : Contains I x) (hy : Contains J y) : Contains (I.mul J) (x * y) := by sorry
