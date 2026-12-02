-- Prove2me | Theorems.hex_e3.hex_f4.Thm_UnitaryProducts_PaperProof_frameOp_one
-- name    : UnitaryProducts.PaperProof.frameOp_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:43:40.417951+00:00
-- url     : https://prove2.me/theorems/e3f495ad-2948-5881-a7d9-1aec268e34d7
-- title:
--   Paper Proof: frame Op one
-- statement:
--   The canonical end-value operator sends the identity to `1/12` times the
--   identity: only equal-eigenvalue entries survive in its eigenbasis formula.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredUnitSteps.lean#L252-L268
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredUnitSteps.lean#L252-L268

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_0d.hex_82.Def_UnitaryProducts_PaperProof_WalkCutFormula
public import Definitions.hex_a6.hex_09.Def_UnitaryProducts_PaperProof_RotatingFrame
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_69.hex_b7.Def_UnitaryProducts_PaperProof_CenteredUnitSteps
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.frameOp_one {H : 𝕄} (hH : H.IsHermitian) {w : ℝ}
    (hw : w < 2 * π) (hwidth : ∀ p q, |hH.eigenvalues p - hH.eigenvalues q| ≤ w) :
    frameOp H (1 : 𝕄) = (1 / 12 : ℂ) • (1 : 𝕄) := by sorry
