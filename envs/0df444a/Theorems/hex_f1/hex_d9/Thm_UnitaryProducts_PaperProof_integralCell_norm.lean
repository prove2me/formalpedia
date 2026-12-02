-- Prove2me | Theorems.hex_f1.hex_d9.Thm_UnitaryProducts_PaperProof_integralCell_norm
-- name    : UnitaryProducts.PaperProof.integralCell_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:30:22.864683+00:00
-- url     : https://prove2.me/theorems/f1d9d52f-f911-5657-a110-ada6f8360687
-- title:
--   Paper Proof: integral Cell norm
-- statement:
--   Unitary conjugation and the integral triangle inequality bound growth from
--   its actual center value, as in Lemma A.1(ii), for either sign of the local time.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/IntegralCell.lean#L366-L377
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/IntegralCell.lean#L366-L377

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
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.integralCell_norm {Ω : 𝕄} (hΩ : Ω.IsHermitian) (D : 𝕄) (τ : ℝ) :
    ‖integralCell Ω D τ‖ ≤ ‖integralCell Ω D 0‖ + τ ^ 2 * ‖D‖ / 2 := by sorry
