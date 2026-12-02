-- Prove2me | Theorems.hex_ef.hex_37.Thm_UnitaryProducts_PaperProof_unitSupNorm_shift_lipschitz
-- name    : UnitaryProducts.PaperProof.unitSupNorm_shift_lipschitz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:43:32.030236+00:00
-- url     : https://prove2.me/theorems/ef37c3f3-550b-540b-b14f-89f7bcd6713f
-- title:
--   Paper Proof: unit Sup Norm shift lipschitz
-- statement:
--   The maximum over the compact time interval is Lipschitz in the scalar shift.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredUnitSteps.lean#L151-L171
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredUnitSteps.lean#L151-L171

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

theorem UnitaryProducts.PaperProof.unitSupNorm_shift_lipschitz [NeZero d] {D : ℝ → 𝕄}
    (hD : ContinuousOn D (Icc (0 : ℝ) 1)) :
    LipschitzWith 1 (fun b : ℝ ↦ unitSupNorm (fun s ↦ D s - b • (1 : 𝕄))) := by sorry
