-- Prove2me | Theorems.hex_f6.hex_d5.Thm_UnitaryProducts_norm_frameOp_sub_le
-- name    : UnitaryProducts.norm_frameOp_sub_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:11:54.313374+00:00
-- url     : https://prove2.me/theorems/f6d567d9-2c19-5f1a-886e-e2e57c70dee3
-- title:
--   Unitary Products: norm frame Op sub le
-- statement:
--   The multiplier changes by the input difference plus the commutator-series variation.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/FrameOperator.lean#L204-L242
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/FrameOperator.lean#L204-L242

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

theorem UnitaryProducts.norm_frameOp_sub_le [NeZero d] {h h' D D' : 𝕄} {c c' w : ℝ}
    (hw : w < 2 * π) (hwidth : ‖h - (c : ℂ) • 1‖ ≤ w / 2)
    (hwidth' : ‖h' - (c' : ℂ) • 1‖ ≤ w / 2) :
    ‖frameOp h D - frameOp h' D'‖ ≤
      frameBound w * ‖D - D'‖ + 2 * frameLip w * ‖D'‖ * ‖h - h'‖ := by sorry
