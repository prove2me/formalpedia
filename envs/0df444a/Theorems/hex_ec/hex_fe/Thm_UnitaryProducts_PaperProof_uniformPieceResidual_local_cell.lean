-- Prove2me | Theorems.hex_ec.hex_fe.Thm_UnitaryProducts_PaperProof_uniformPieceResidual_local_cell
-- name    : UnitaryProducts.PaperProof.uniformPieceResidual_local_cell
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:34:03.466833+00:00
-- url     : https://prove2.me/theorems/ecfeb713-95eb-588f-bd52-e3b315065b10
-- title:
--   Paper Proof: uniform Piece Residual local cell
-- statement:
--   The cell residual used in the global bound is the Section 4 residual identity,
--   with the local-time interval restricted to the physical Hamiltonian domain.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformCells.lean#L218-L270
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UniformCells.lean#L218-L270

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

theorem UnitaryProducts.PaperProof.uniformPieceResidual_local_cell (T : ℝ) {N : ℕ} (hN : 0 < N)
    (H Hd : ℝ → 𝕄) (hH : IsTimeDepHamiltonian H)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    (hc : ContinuousOn Hd (Icc (0 : ℝ) 1)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    :
    let Y := uniformCorrectionPiece T N H Hd hH
    let r : ℝ := clock (N * s)
    let K := fun σ : ℝ ↦ (T / N) • H ((r + σ) / N)
    let Kd := fun σ : ℝ ↦ (T / (N : ℝ) ^ 2) • Hd ((r + σ) / N)
    uniformPieceResidual T N H Y s = (N : ℝ) •
      ((∫ σ in (0 : ℝ)..((N : ℝ) * s - clock (N * s)), Kd σ - Kd 0) -
        I • ((K (((N : ℝ) * s - clock (N * s))) - K 0) * Y (clock (N * s)) s)) := by sorry
