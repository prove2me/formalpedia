-- Prove2me | Theorems.hex_e8.hex_23.Thm_UnitaryProducts_PaperProof_frameOp_arbitrary_eigenbasis_entry
-- name    : UnitaryProducts.PaperProof.frameOp_arbitrary_eigenbasis_entry
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:55:38.818481+00:00
-- url     : https://prove2.me/theorems/e8236f89-6dc2-50ad-8a2a-03bbd1ab0fdb
-- title:
--   Paper Proof: frame Op arbitrary eigenbasis entry
-- statement:
--   The Section 4.1 multiplier `frameOp Ω E` has entries `N(evp-evq) E_pq`
--   in every unitary eigenbasis. Its definition is therefore independent of the basis.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/MatrixSeries.lean#L48-L76
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/MatrixSeries.lean#L48-L76

module
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Definitions.hex_b7.hex_df.Def_UnitaryProducts_PaperProof_MatrixSeries
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator
open Complex Real Set Matrix
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
set_option maxHeartbeats 800000

theorem UnitaryProducts.PaperProof.frameOp_arbitrary_eigenbasis_entry [NeZero d] {Ω : 𝕄}
    (hΩ : Ω.IsHermitian) {w : ℝ} (hw : w < 2 * π)
    (hwidth : ∀ p q, |hΩ.eigenvalues p - hΩ.eigenvalues q| ≤ w)
    (E : 𝕄) (U : Matrix.unitaryGroup (Fin d) ℂ) (ev : Fin d → ℝ)
    (hdiag : star (U : 𝕄) * Ω * (U : 𝕄) = diagonal (fun p ↦ (ev p : ℂ)))
    (hev : ∀ p q, |ev p - ev q| < 2 * π) (p q : Fin d) :
    (star (U : 𝕄) * frameOp Ω E * (U : 𝕄)) p q =
      (frameMult (ev p - ev q) : ℂ) * (star (U : 𝕄) * E * (U : 𝕄)) p q := by sorry
