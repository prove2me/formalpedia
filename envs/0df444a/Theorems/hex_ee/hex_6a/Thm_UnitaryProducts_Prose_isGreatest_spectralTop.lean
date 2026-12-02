-- Prove2me | Theorems.hex_ee.hex_6a.Thm_UnitaryProducts_Prose_isGreatest_spectralTop
-- name    : UnitaryProducts.Prose.isGreatest_spectralTop
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:28:06.262037+00:00
-- url     : https://prove2.me/theorems/ee6a8ed4-cdb0-5aaa-91c5-3b06779976f0
-- title:
--   Prose: is Greatest spectral Top
-- statement:
--   Section 4, transfer paragraph: `-spectralBottom (-A)` is the largest eigenvalue.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L407-L419
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L407-L419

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
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.isGreatest_spectralTop {A : 𝕄} (hA : A.IsHermitian) :
    IsGreatest (spectrum ℝ A) (-spectralBottom (-A)) := by sorry
