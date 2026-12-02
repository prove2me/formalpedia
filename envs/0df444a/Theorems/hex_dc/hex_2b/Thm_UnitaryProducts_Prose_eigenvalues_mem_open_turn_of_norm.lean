-- Prove2me | Theorems.hex_dc.hex_2b.Thm_UnitaryProducts_Prose_eigenvalues_mem_open_turn_of_norm
-- name    : UnitaryProducts.Prose.eigenvalues_mem_open_turn_of_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:31:41.415403+00:00
-- url     : https://prove2.me/theorems/dc2b4350-c375-5161-bf6a-1408c957c7f0
-- title:
--   Prose: eigenvalues mem open turn of norm
-- statement:
--   Section 4, the norm description of a centered open turn implies its spectral description.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L346-L364
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L346-L364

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

theorem UnitaryProducts.Prose.eigenvalues_mem_open_turn_of_norm {H : 𝕄} (hH : H.IsHermitian) {α : ℝ}
    (hn : ‖H - ((α + π : ℝ) : ℂ) • 1‖ < π) :
    ∀ i, hH.eigenvalues i ∈ Ioo α (α + 2 * π) := by sorry
