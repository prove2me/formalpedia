-- Prove2me | Theorems.hex_ef.hex_47.Thm_UnitaryProducts_PaperProof_phase_spectrum_in_span
-- name    : UnitaryProducts.PaperProof.phase_spectrum_in_span
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:52:15.186163+00:00
-- url     : https://prove2.me/theorems/ef47b72b-76b3-5f78-bd2f-2a622bbb8b01
-- title:
--   Paper Proof: phase spectrum in span
-- statement:
--   Inside one spectral span shorter than a full turn, no nonzero translate
--   of a spectral point lies in that span.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PeriodicSpectrum.lean#L90-L114
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/PeriodicSpectrum.lean#L90-L114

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

theorem UnitaryProducts.PaperProof.phase_spectrum_in_span {H : 𝕄} (hH : H.IsHermitian) {w θ : ℝ}
    (hw : w < 2 * π)
    (hwidth : ∀ i j, |hH.eigenvalues i - hH.eigenvalues j| ≤ w)
    (hθ : θ ∈ Icc (spectralBottom H) ((-spectralBottom (-H)))) :
    Complex.exp (-I * (θ : ℂ)) ∈ spectrum ℂ (evol H 1) ↔ θ ∈ spectrum ℝ H := by sorry
