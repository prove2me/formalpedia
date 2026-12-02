-- Prove2me | Theorems.hex_f7.hex_7d.Thm_UnitaryProducts_PaperProof_unitPhysicalResidual_integral
-- name    : UnitaryProducts.PaperProof.unitPhysicalResidual_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:34:30.535557+00:00
-- url     : https://prove2.me/theorems/f77dfe26-6b31-5215-a221-031e91df6b56
-- title:
--   Paper Proof: unit Physical Residual integral
-- statement:
--   Changing from normalized time to physical time preserves the residual integral.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformCells.lean#L708-L716
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformCells.lean#L708-L716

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

theorem UnitaryProducts.PaperProof.unitPhysicalResidual_integral {T : ℕ} (hT : 0 < T) (H Hd : ℝ → 𝕄)
    (hH : IsTimeDepHamiltonian H) :
    (∫ t in (0 : ℝ)..T, ‖unitPhysicalResidual T H Hd hH t‖) =
      ∫ s in (0 : ℝ)..1,
        ‖uniformPieceResidual T T H (uniformCorrectionPiece T T H Hd hH) s‖ := by sorry
