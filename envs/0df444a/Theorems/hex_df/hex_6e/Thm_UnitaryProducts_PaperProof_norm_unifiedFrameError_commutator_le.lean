-- Prove2me | Theorems.hex_df.hex_6e.Thm_UnitaryProducts_PaperProof_norm_unifiedFrameError_commutator_le
-- name    : UnitaryProducts.PaperProof.norm_unifiedFrameError_commutator_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:33:16.817416+00:00
-- url     : https://prove2.me/theorems/df6ee11d-6e2b-5776-b721-135dda840cea
-- title:
--   Paper Proof: norm unified Frame Error commutator le
-- statement:
--   The closed Jacobi expression is bounded by the positive-series estimate
--   for `N-N(0)` and the elementary commutator bound.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CommutatorTelescope.lean#L273-L299
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CommutatorTelescope.lean#L273-L299

module
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_72.hex_ad.Def_UnitaryProducts_PaperProof_CommutatorTelescope
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Matrix.Norms.L2Operator Topology BigOperators
open Complex Real Set Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper.UnitStepsProse
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.norm_unifiedFrameError_commutator_le [NeZero d] {Ω : 𝕄}
    (hΩ : Ω.IsHermitian) {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π)
    (hwidth : ∀ p q, |hΩ.eigenvalues p - hΩ.eigenvalues q| ≤ w) (B D : 𝕄) :
    ‖unifiedFrameError Ω (adL Ω B) D‖ ≤
      4 * (frameBound w - frameBound 0) * ‖B‖ * ‖D‖ := by sorry
