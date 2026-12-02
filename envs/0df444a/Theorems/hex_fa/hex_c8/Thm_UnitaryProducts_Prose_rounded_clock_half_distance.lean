-- Prove2me | Theorems.hex_fa.hex_c8.Thm_UnitaryProducts_Prose_rounded_clock_half_distance
-- name    : UnitaryProducts.Prose.rounded_clock_half_distance
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:36:35.077324+00:00
-- url     : https://prove2.me/theorems/fac8fdbf-dea8-5179-ae48-e0f21bd5866d
-- title:
--   Prose: rounded clock half distance
-- statement:
--   Section 5, rounding the clock: distance to the chosen integer is at most one half.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L133-L138
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L133-L138

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Corrector
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose

theorem UnitaryProducts.Prose.rounded_clock_half_distance (x : ℝ) :
    |x - (⌊x + 1 / 2⌋ : ℤ)| ≤ 1 / 2 := by sorry
