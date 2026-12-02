-- Prove2me | Theorems.hex_dd.hex_80.Thm_UnitaryProducts_Prose_eq_of_evol_eq_open_turn
-- name    : UnitaryProducts.Prose.eq_of_evol_eq_open_turn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:31:54.082475+00:00
-- url     : https://prove2.me/theorems/dd807402-ee8d-5b23-966c-9c5c9a254a19
-- title:
--   Prose: eq of evol eq open turn
-- statement:
--   Section 4, the logarithm in an open turn is unique under precisely the open-turn
--   spectral hypotheses, with no preassigned closed-window margin.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L560-L572
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnitStepsWalks.lean#L560-L572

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

theorem UnitaryProducts.Prose.eq_of_evol_eq_open_turn {H K : 𝕄} (hH : H.IsHermitian) (hK : K.IsHermitian)
    {α : ℝ} (hevH : ∀ i, hH.eigenvalues i ∈ Ioo α (α + 2 * π))
    (hevK : ∀ i, hK.eigenvalues i ∈ Ioo α (α + 2 * π))
    (he : evol H 1 = evol K 1) : H = K := by sorry
