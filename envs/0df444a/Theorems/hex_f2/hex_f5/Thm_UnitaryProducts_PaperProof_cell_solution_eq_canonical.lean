-- Prove2me | Theorems.hex_f2.hex_f5.Thm_UnitaryProducts_PaperProof_cell_solution_eq_canonical
-- name    : UnitaryProducts.PaperProof.cell_solution_eq_canonical
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:33:43.911811+00:00
-- url     : https://prove2.me/theorems/f2f50e8f-b22d-544b-bc02-1019ab94b92c
-- title:
--   Paper Proof: cell solution eq canonical
-- statement:
--   Solutions of the local corrector equation with the prescribed left value
--   agree with the canonical corrector on the closed cell, by ODE uniqueness.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LocalCell.lean#L280-L298
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LocalCell.lean#L280-L298

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_01.hex_f9.Def_UnitaryProducts_PaperProof_ClosedCellConstruction
public import Definitions.hex_30.hex_7e.Def_UnitaryProducts_Prose_ResidualAlgebra
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_83.hex_25.Def_UnitaryProducts_PaperProof_CenteredDuhamel
public import Definitions.hex_c8.hex_1e.Def_UnitaryProducts_PaperProof_UniformDerivativeSeries
public import Definitions.hex_bc.hex_91.Def_UnitaryProducts_Paper_UnitComparisonObjects
public import Definitions.hex_14.hex_7f.Def_UnitaryProducts_PaperProof_LocalCell
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.cell_solution_eq_canonical {Ω D : 𝕄} (hΩ : Ω.IsHermitian)
    {Y : ℝ → 𝕄} (hc : ContinuousOn Y (Icc (-1 / 2 : ℝ) (1 / 2)))
    (hd : ∀ τ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt Y (τ • D - I • (Ω * Y τ - Y τ * Ω)) τ)
    (hi : Y (-1 / 2) = (exponentialOperators Ω hΩ D).2.2.1) :
    EqOn Y (periodicCorrectorData Ω hΩ D).2.2 (Icc (-1 / 2 : ℝ) (1 / 2)) := by sorry
