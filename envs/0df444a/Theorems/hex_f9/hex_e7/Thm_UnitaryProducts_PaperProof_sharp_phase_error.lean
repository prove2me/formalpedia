-- Prove2me | Theorems.hex_f9.hex_e7.Thm_UnitaryProducts_PaperProof_sharp_phase_error
-- name    : UnitaryProducts.PaperProof.sharp_phase_error
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:46:09.400154+00:00
-- url     : https://prove2.me/theorems/f9e70109-4070-5595-9714-7480fd336dcc
-- title:
--   Paper Proof: sharp phase error
-- statement:
--   The shared phase computation in Example 4.3, for any real endpoint
--   phase `b`. The paper uses `b = 0` and `b = 1/2`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UnitExamples.lean#L39-L67
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UnitExamples.lean#L39-L67

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_69.hex_b7.Def_UnitaryProducts_PaperProof_CenteredUnitSteps
public import Definitions.hex_b2.hex_77.Def_UnitaryProducts_Prose_SyncSteps
public import Definitions.hex_3e.hex_52.Def_UnitaryProducts_Prose_LocalSteps
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_9b.hex_4a.Def_UnitaryProducts_PaperProof_FactAdjoint
public import Definitions.hex_df.hex_78.Def_UnitaryProducts_Corrector_PeriodicCharacterization
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_6f.hex_41.Def_UnitaryProducts_Prose_SharpnessExpansion
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Definitions.hex_fd.hex_bb.Def_UnitaryProducts_PaperProof_UnitExamples
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof

theorem UnitaryProducts.PaperProof.sharp_phase_error {T : ℕ} (hT : 0 < T)
    {U : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hU : IsEvolution (fun t ↦ sharpFamily (t / T)) U 0 T) (b : ℝ) :
    let Z := Matrix.diagonal ![(1 : ℂ), -1]
    ‖evol Z b * (unitProduct sharpFamily T).1 - U T‖ =
      ‖evol Z (b - 1 / 2 + 1 / (6 * T)) - 1‖ ∧
    ‖evol Z (b - 1 / 2 + 1 / (6 * T)) - 1‖ =
      2 * |Real.sin ((b - 1 / 2 + 1 / (6 * T)) / 2)| := by sorry
