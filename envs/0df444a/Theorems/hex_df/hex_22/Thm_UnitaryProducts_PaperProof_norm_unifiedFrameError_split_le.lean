-- Prove2me | Theorems.hex_df.hex_22.Thm_UnitaryProducts_PaperProof_norm_unifiedFrameError_split_le
-- name    : UnitaryProducts.PaperProof.norm_unifiedFrameError_split_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:34:55.673728+00:00
-- url     : https://prove2.me/theorems/df22c6a7-549e-5fe2-a911-58503cbab101
-- title:
--   Paper Proof: norm unified Frame Error split le
-- statement:
--   The arbitrary split (F-split): linearity, the insertion estimate, and the
--   closed Jacobi expression apply to every decomposition `D = X + [Ω,B]`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CommutatorTelescope.lean#L309-L326
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/CommutatorTelescope.lean#L309-L326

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

theorem UnitaryProducts.PaperProof.norm_unifiedFrameError_split_le [NeZero d] {Ω : 𝕄}
    (hΩ : Ω.IsHermitian) {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π)
    (hwidth : ∀ p q, |hΩ.eigenvalues p - hΩ.eigenvalues q| ≤ w)
    (D X B : 𝕄) (hdecomp : D = X + adL Ω B) :
    ‖unifiedFrameError Ω D D‖ ≤ 2 * frameLip w * ‖X‖ * ‖D‖ +
      4 * (frameBound w - frameBound 0) * ‖B‖ * ‖D‖ := by sorry
