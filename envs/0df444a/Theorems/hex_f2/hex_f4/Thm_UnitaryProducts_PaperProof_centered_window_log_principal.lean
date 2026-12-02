-- Prove2me | Theorems.hex_f2.hex_f4.Thm_UnitaryProducts_PaperProof_centered_window_log_principal
-- name    : UnitaryProducts.PaperProof.centered_window_log_principal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:37:27.418152+00:00
-- url     : https://prove2.me/theorems/f2f4bcac-cfc3-5aa1-9e78-b961e396ff75
-- title:
--   Paper Proof: centered window log principal
-- statement:
--   Conversely, the logarithm in the centered prescribed window is the
--   principal logarithm and has norm at most half the width.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PeriodicSpectrum.lean#L52-L59
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PeriodicSpectrum.lean#L52-L59

module
public import Definitions.hex_c3.hex_23.Def_UnitaryProducts_PaperProof_PrincipalLog
public import Definitions.hex_78.hex_83.Def_UnitaryProducts_Paper_SpectralWindow
public import Definitions.hex_5b.hex_39.Def_UnitaryProducts_PaperProof_PeriodicSpectrum
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper UnitaryProducts.Prose
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.centered_window_log_principal {H W : 𝕄} (hH : H.IsHermitian) {w : ℝ}
    (hw0 : 0 ≤ w) (hw : w < 2 * π) (he : evol H 1 = W)
    (hwin : ∀ i, hH.eigenvalues i ∈ Icc (-w / 2) (-w / 2 + w)) :
    H = I • cfc Complex.log W ∧ ‖H‖ ≤ w / 2 := by sorry
