-- Prove2me | Theorems.hex_ec.hex_2c.Thm_UnitaryProducts_Prose_full_cell_clock_integral
-- name    : UnitaryProducts.Prose.full_cell_clock_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:51:38.984493+00:00
-- url     : https://prove2.me/theorems/ec2c480c-ce26-5089-bbae-f9e1784c74f6
-- title:
--   Prose: full cell clock integral
-- statement:
--   Section 5: the signed clock error has zero integral over every full centered
--   cell. The single tie at the right endpoint has measure zero.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Discussion.lean#L66-L85
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/Discussion.lean#L66-L85

module
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_38.hex_a0.Def_UnitaryProducts_Prose_Discussion
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts UnitaryProducts.Prose
open Paper.UnitStepsProse MeasureTheory Set

theorem UnitaryProducts.Prose.full_cell_clock_integral (j : ℤ) :
    (∫ t in ((j : ℝ) - 1 / 2)..((j : ℝ) + 1 / 2), t - (clock t : ℝ)) = 0 := by sorry
