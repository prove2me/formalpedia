-- Prove2me | Theorems.hex_fc.hex_29.Thm_UnitaryProducts_PaperProof_affine_self_variation
-- name    : UnitaryProducts.PaperProof.affine_self_variation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:44:41.346153+00:00
-- url     : https://prove2.me/theorems/fc29f508-9634-50d8-97bd-97c5e5a8e011
-- title:
--   Paper Proof: affine self variation
-- statement:
--   Integrate the local self-curve estimate along an affine segment.
--   The derivative estimate is the sole analytic input supplied by Lemma A.3.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/AffineJumps.lean#L217-L231
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/AffineJumps.lean#L217-L231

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
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "J" => Icc (0 : ℝ) 1
set_option maxHeartbeats 800000

theorem UnitaryProducts.PaperProof.affine_self_variation [NeZero d] {A B : 𝕄}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {w η : ℝ} (hw : w < 2 * π)
    (hAw : ∀ p q, |hA.eigenvalues p - hA.eigenvalues q| ≤ w)
    (hBw : ∀ p q, |hB.eigenvalues p - hB.eigenvalues q| ≤ w)
    (hpoint : ∀ s ∈ J,
      ‖derivWithin (fun t ↦ frameOp (jumpSegment A B t) (B - A)) J s‖ ≤
        η * ‖B - A‖ ^ 2) :
    ‖frameOp B (B - A) - frameOp A (B - A)‖ ≤ η * ‖B - A‖ ^ 2 := by sorry
