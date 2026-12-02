-- Prove2me | Theorems.hex_ea.hex_fa.Thm_UnitaryProducts_PaperProof_unitProduct_truncation_split
-- name    : UnitaryProducts.PaperProof.unitProduct_truncation_split
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:25:03.208807+00:00
-- url     : https://prove2.me/theorems/eafae422-c8f2-5c3d-bf26-c36197ca9013
-- title:
--   Paper Proof: unit Product truncation split
-- statement:
--   The single triangle-inequality display in the unit-step comparison, after unitary invariance.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredUnitSteps.lean#L121-L128
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CenteredUnitSteps.lean#L121-L128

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

theorem UnitaryProducts.PaperProof.unitProduct_truncation_split {H A : ℝ → 𝕄} (T : ℕ)
    (hH : IsTimeDepHamiltonian H) (X : 𝕄) :
    ‖evol (H 1) (1 / 2) * (unitProduct A T).1 * evol (H 0) (-(1 / 2)) - X‖ ≤
      ‖(unitProduct A T).1 - (unitProduct H T).1‖ +
        ‖evol (H 1) (1 / 2) * (unitProduct H T).1 * evol (H 0) (-(1 / 2)) - X‖ := by sorry
