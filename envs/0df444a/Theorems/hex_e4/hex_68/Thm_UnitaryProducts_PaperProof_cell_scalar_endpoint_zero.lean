-- Prove2me | Theorems.hex_e4.hex_68.Thm_UnitaryProducts_PaperProof_cell_scalar_endpoint_zero
-- name    : UnitaryProducts.PaperProof.cell_scalar_endpoint_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:29:51.965158+00:00
-- url     : https://prove2.me/theorems/e468e169-75f4-58fb-959b-2f35c31de38e
-- title:
--   Paper Proof: cell scalar endpoint zero
-- statement:
--   At zero frequency both endpoint integrals equal one eighth.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/IntegralCell.lean#L62-L73
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/IntegralCell.lean#L62-L73

module
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_09.hex_34.Def_UnitaryProducts_Comparison_EndpointComparison
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_50.hex_14.Def_UnitaryProducts_PaperProof_IntegralCell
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

theorem UnitaryProducts.PaperProof.cell_scalar_endpoint_zero {τ : ℝ} (hτ : τ = 1 / 2 ∨ τ = -1 / 2) :
    (∫ s in (0 : ℝ)..τ, (s : ℂ) * Complex.exp (I * s * (0 : ℝ))) = 1 / 8 ∧
    ((frameMult 0 - frameMult (0 / 2) / 2 : ℝ) : ℂ) +
      Complex.exp (I * τ * (0 : ℝ)) * (frameMult 0 : ℂ) = 1 / 8 := by sorry
