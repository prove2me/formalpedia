-- Prove2me | Theorems.hex_e9.hex_e4.Thm_UnitaryProducts_PaperProof_frameOp_sub_zero_series
-- name    : UnitaryProducts.PaperProof.frameOp_sub_zero_series
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:32:56.8904+00:00
-- url     : https://prove2.me/theorems/e9e4f92c-12ed-57f6-a17f-b32001c6fbde
-- title:
--   Paper Proof: frame Op sub zero series
-- statement:
--   Removing the constant coefficient gives the series for `N(ad Ω)-N(0)`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CommutatorTelescope.lean#L219-L231
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CommutatorTelescope.lean#L219-L231

module
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_72.hex_ad.Def_UnitaryProducts_PaperProof_CommutatorTelescope
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Matrix.Norms.L2Operator Topology BigOperators
open Complex Real Set Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper.UnitStepsProse
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.frameOp_sub_zero_series [NeZero d] (Ω D : 𝕄)
    (ha : ‖I • adL Ω‖ < 2 * π) :
    frameOp Ω D - (frameBound 0 : ℂ) • D = ∑' n : ℕ,
      ((frameCoeff (n + 1) : ℝ) : ℂ) • (adL Ω ^ (n + 1)) D := by sorry
