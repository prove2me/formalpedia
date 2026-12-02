-- Prove2me | Theorems.hex_f3.hex_38.Thm_UnitaryProducts_PaperProof_cell_center_multiplier_bound
-- name    : UnitaryProducts.PaperProof.cell_center_multiplier_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:31:40.985152+00:00
-- url     : https://prove2.me/theorems/f338a912-2bd8-500f-98e9-ad0fb04b8819
-- title:
--   Paper Proof: cell center multiplier bound
-- statement:
--   Lemma A.1: read the center norm from the cosecant multiplier. The
--   positive Taylor series gives the middle inequality, and the scalar center
--   identity identifies its majorant with the printed cosecant constant.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ClosedCellConstruction.lean#L87-L103
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ClosedCellConstruction.lean#L87-L103

module
public import Definitions.hex_50.hex_14.Def_UnitaryProducts_PaperProof_IntegralCell
public import Definitions.hex_01.hex_f9.Def_UnitaryProducts_PaperProof_ClosedCellConstruction
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.cell_center_multiplier_bound {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π)
    {Ω : 𝕄} (hΩ : Ω.IsHermitian)
    (hwidth : ∀ p q, |hΩ.eigenvalues p - hΩ.eigenvalues q| ≤ w) (D : 𝕄) :
    ‖closedCell Ω hΩ D 0‖ =
        ‖complexSpectralMultiplier Ω hΩ (closedCellMultiplier 0) D‖ ∧
    ‖complexSpectralMultiplier Ω hΩ (closedCellMultiplier 0) D‖ ≤
        -(closedCellMultiplier 0 w).re * ‖D‖ ∧
    -(closedCellMultiplier 0 w).re = cellConstant w := by sorry
