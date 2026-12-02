-- Prove2me | Theorems.hex_f5.hex_b3.Thm_UnitaryProducts_Corrector_summable_frameCoeff_power
-- name    : UnitaryProducts.Corrector.summable_frameCoeff_power
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:03:16.479883+00:00
-- url     : https://prove2.me/theorems/f5b3d97f-ffa4-5a1c-b004-b72a6da9fb53
-- title:
--   Corrector: summable frame Coeff power
-- statement:
--   The coefficient sequence, with zero odd terms, converges at every `|x|<2π`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PartialFractions.lean#L143-L147
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PartialFractions.lean#L143-L147

module
public import Mathlib
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
set_option autoImplicit true
@[expose] public section
public section
open Real
open scoped BigOperators
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector

theorem UnitaryProducts.Corrector.summable_frameCoeff_power {x : ℝ} (hx : |x| < 2 * π) :
    Summable (fun n : ℕ ↦ frameCoeff n * x ^ n) := by sorry
