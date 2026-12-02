-- Prove2me | Theorems.hex_ed.hex_a9.Thm_UnitaryProducts_PaperProof_jump_average_endpoint_errors
-- name    : UnitaryProducts.PaperProof.jump_average_endpoint_errors
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:34:52.932833+00:00
-- url     : https://prove2.me/theorems/eda96fe2-95e7-51e3-b501-ec49625e514d
-- title:
--   Paper Proof: jump average endpoint errors
-- statement:
--   Both endpoint errors of an averaged Lipschitz function are bounded by
--   half the Lipschitz constant times the cell length.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/AffineJumps.lean#L44-L87
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/AffineJumps.lean#L44-L87

module
public import Definitions.hex_44.hex_06.Def_UnitaryProducts_PaperProof_UnifiedJumpsSupport
public import Definitions.hex_4d.hex_bf.Def_UnitaryProducts_PaperProof_AffineJumps
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Complex Set Filter MeasureTheory
open scoped Topology BigOperators Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.PaperProof
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
local notation "J" => Icc (0 : ℝ) 1
set_option maxHeartbeats 800000

theorem UnitaryProducts.PaperProof.jump_average_endpoint_errors {f : ℝ → E} {a b h : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b))
    (hlip : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ‖f t - f s‖ ≤ h * |t - s|) :
    ‖f b - (1 / (b - a)) • (∫ s in a..b, f s)‖ ≤ h * (b - a) / 2 ∧
    ‖(1 / (b - a)) • (∫ s in a..b, f s) - f a‖ ≤ h * (b - a) / 2 := by sorry
