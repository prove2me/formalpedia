-- Prove2me | Theorems.hex_f9.hex_ea.Thm_Helfgott_measurableSet_majorArcs_book
-- name    : Helfgott.measurableSet_majorArcs_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-07T15:42:17.868951+00:00
-- url     : https://prove2.me/theorems/f9ea5e64-14a6-52bf-ae58-b1c8736d54d4
-- title:
--   Measurability of the major arcs
-- statement:
--   The major arcs $\mathfrak M_{\delta,r}(x)$ are a measurable subset of $\mathbb R/\mathbb Z$: they are a finite union of balls around the fractions $a/q$ with $q \leq r$ (odd) or $q \leq 2r$ (even).
-- source:
--   calr3/ternary-goldbach, TernaryGoldbach/MinorArcs/OffArcs.lean: measurableSet_majorArcs

import Mathlib
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Definitions.hex_ef.hex_bb.Def_Helfgott_WeightedCounting
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
open MeasureTheory Set Finset
open scoped BigOperators

namespace Helfgott

theorem measurableSet_majorArcs_book (δ : ℝ) (r : ℕ) (x : ℝ) :
    MeasurableSet (majorArcs δ r x) := by sorry

end Helfgott
