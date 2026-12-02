-- Prove2me | Theorems.hex_f6.hex_16.Thm_UnitaryProducts_PaperProof_square_quadrature
-- name    : UnitaryProducts.PaperProof.square_quadrature
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:42:00.176858+00:00
-- url     : https://prove2.me/theorems/f616e844-7667-58c9-995e-67577bb71096
-- title:
--   Paper Proof: square quadrature
-- statement:
--   The first line of Lemma A.2's quadrature display, including zero width.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ResolventQuadratures.lean#L55-L74
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ResolventQuadratures.lean#L55-L74

module
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_1c.hex_ff.Def_UnitaryProducts_PaperProof_ResolventQuadratures
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set MeasureTheory
open UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts UnitaryProducts.PaperProof

theorem UnitaryProducts.PaperProof.square_quadrature {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) :
    (1 / 2 : ℝ) * (∫ v : ℝ in (-1 : ℝ)..1, 1 / radius w v) = walkLogSlope w := by sorry
