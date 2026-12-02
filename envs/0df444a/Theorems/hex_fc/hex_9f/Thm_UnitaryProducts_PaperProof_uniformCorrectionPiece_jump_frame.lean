-- Prove2me | Theorems.hex_fc.hex_9f.Thm_UnitaryProducts_PaperProof_uniformCorrectionPiece_jump_frame
-- name    : UnitaryProducts.PaperProof.uniformCorrectionPiece_jump_frame
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:34:36.371999+00:00
-- url     : https://prove2.me/theorems/fc9f34fa-3b71-5ab4-b92c-61796b8e2428
-- title:
--   Paper Proof: uniform Correction Piece jump frame
-- statement:
--   At every switch the jump is the difference of the spectral endpoint values,
--   with the common scale extracted exactly.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformCells.lean#L777-L795
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformCells.lean#L777-L795

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_14.hex_7f.Def_UnitaryProducts_PaperProof_LocalCell
public import Definitions.hex_80.hex_b4.Def_UnitaryProducts_PaperProof_ThmComparison
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_83.hex_cd.Def_UnitaryProducts_PaperProof_UniformCellGeometry
public import Definitions.hex_d2.hex_4b.Def_UnitaryProducts_PaperProof_UniformCellIntegrals
public import Definitions.hex_ba.hex_0f.Def_UnitaryProducts_Prose_ResidualPointwise
public import Definitions.hex_17.hex_36.Def_UnitaryProducts_Prose_FinalSteps
public import Definitions.hex_03.hex_1d.Def_UnitaryProducts_PaperProof_UniformCells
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
attribute [local instance] UnitaryProducts.PaperProof.uniformMeasurableSpace
attribute [local instance] UnitaryProducts.PaperProof.uniformBorelSpace

theorem UnitaryProducts.PaperProof.uniformCorrectionPiece_jump_frame (T : ℝ) (N : ℕ)
    (H Hd : ℝ → 𝕄) (hH : IsTimeDepHamiltonian H)
    {w : ℝ} (hw : w < 2 * π) (hwidth : AllSampleWidth T N H hH w)
    {j : ℤ} (hj : 1 ≤ j) (hjN : j ≤ (N : ℤ)) :
    let Yr := allSampleCorrectorFamily T N H Hd hH
    let Yb := fun s ↦ frameOp ((T / N) • H s) (Hd s)
    Yr j (-(1/2)) - Yr (j - 1) (1/2) = (T/(N:ℝ)^2) •
      (Yb (((j:ℤ):ℝ)/N) - Yb (((j - 1):ℝ)/N)) := by sorry
