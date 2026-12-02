-- Prove2me | Theorems.hex_fb.hex_e5.Thm_UnitaryProducts_norm_frameOp_le
-- name    : UnitaryProducts.norm_frameOp_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:11:47.288513+00:00
-- url     : https://prove2.me/theorems/fbe5b6f5-92a6-5498-9356-f08c0c5b6287
-- title:
--   Unitary Products: norm frame Op le
-- statement:
--   The commutator series satisfies the scalar-majorant norm bound.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/FrameOperator.lean#L193-L201
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/FrameOperator.lean#L193-L201

module
public import Definitions.hex_52.hex_56.Def_UnitaryProducts_Corrector_IntegratedComparison
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator
open Real
noncomputable section
open UnitaryProducts
open UnitaryProducts.Corrector Complex Set MeasureTheory
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.norm_frameOp_le [NeZero d] {h D : 𝕄} {c w : ℝ} (hw : w < 2 * π)
    (hwidth : ‖h - (c : ℂ) • 1‖ ≤ w / 2) : ‖frameOp h D‖ ≤ frameBound w * ‖D‖ := by sorry
