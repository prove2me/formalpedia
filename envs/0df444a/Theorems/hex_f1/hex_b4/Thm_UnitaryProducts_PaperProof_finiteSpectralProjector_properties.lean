-- Prove2me | Theorems.hex_f1.hex_b4.Thm_UnitaryProducts_PaperProof_finiteSpectralProjector_properties
-- name    : UnitaryProducts.PaperProof.finiteSpectralProjector_properties
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:42:30.923146+00:00
-- url     : https://prove2.me/theorems/f1b483d2-c876-5f68-bda5-161a0624f57b
-- title:
--   Paper Proof: finite Spectral Projector properties
-- statement:
--   The characteristic functions give self-adjoint idempotent projectors.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LemWalkLog.lean#L81-L98
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/LemWalkLog.lean#L81-L98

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
omit [NeZero d]

theorem UnitaryProducts.PaperProof.finiteSpectralProjector_properties (U : 𝕄) (z : ℂ) :
    (finiteSpectralProjector U z).IsHermitian ∧
    finiteSpectralProjector U z * finiteSpectralProjector U z =
      finiteSpectralProjector U z := by sorry
