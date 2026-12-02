-- Prove2me | Theorems.hex_f6.hex_9e.Thm_UnitaryProducts_Corrector_summable_centerEvenCoeff
-- name    : UnitaryProducts.Corrector.summable_centerEvenCoeff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:05:04.986842+00:00
-- url     : https://prove2.me/theorems/f69e518e-147a-569c-9951-aefc4afbeaec
-- title:
--   Corrector: summable center Even Coeff
-- statement:
--   The cosecant coefficient sum converges absolutely.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PartialFractions.lean#L169-L172
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PartialFractions.lean#L169-L172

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

theorem UnitaryProducts.Corrector.summable_centerEvenCoeff (k : ℕ) :
    Summable (fun m : ℕ ↦ (-1 : ℝ) ^ m *
      (2 / (2 * π * (m + 1 : ℝ)) ^ (2 * k + 2))) := by sorry
