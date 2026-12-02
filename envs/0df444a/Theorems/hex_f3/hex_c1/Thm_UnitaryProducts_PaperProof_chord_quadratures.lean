-- Prove2me | Theorems.hex_f3.hex_c1.Thm_UnitaryProducts_PaperProof_chord_quadratures
-- name    : UnitaryProducts.PaperProof.chord_quadratures
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:42:44.688403+00:00
-- url     : https://prove2.me/theorems/f3c17806-8822-52ae-a621-fc24b52b2809
-- title:
--   Paper Proof: chord quadratures
-- statement:
--   The paper's quadratures use `v=2u-1`, then the arctangent primitive,
--   odd cancellation, and the inverse-cube primitive, as in the displayed proof.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LemWalkLog.lean#L241-L248
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LemWalkLog.lean#L241-L248

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_09.hex_97.Def_UnitaryProducts_Prose_WalkLogLocal
public import Definitions.hex_17.hex_36.Def_UnitaryProducts_Prose_FinalSteps
public import Definitions.hex_1b.hex_98.Def_UnitaryProducts_PaperProof_SpectralProofSteps
public import Definitions.hex_1c.hex_ff.Def_UnitaryProducts_PaperProof_ResolventQuadratures
public import Definitions.hex_04.hex_72.Def_UnitaryProducts_PaperProof_LemWalkLog
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.chord_quadratures {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) :
    (∫ u : ℝ in (0 : ℝ)..1,
      ((Real.sqrt (1 - 2 * u * (1 - u) * (1 - Real.cos (w / 2))))⁻¹) ^ 2) =
        walkLogSlope w ∧
    (∫ u : ℝ in (0 : ℝ)..1, (2 * u) *
      ((Real.sqrt (1 - 2 * u * (1 - u) * (1 - Real.cos (w / 2))))⁻¹) ^ 3) =
        (Real.cos (w / 4))⁻¹ ^ 2 := by sorry
