-- Prove2me | Theorems.hex_e4.hex_22.Thm_UnitaryProducts_Paper_exactGap_le_gb
-- name    : UnitaryProducts.Paper.exactGap_le_gb
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:32:30.044493+00:00
-- url     : https://prove2.me/theorems/e422930d-4a43-5316-9333-b934fc445204
-- title:
--   Paper: exact Gap le gb
-- statement:
--   The exact gap is at most every distance from an eigenvalue in the band to one outside it: the
--   lower-bound clause of `jrsCoefficientTracked` for $g = \Gamma$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/TrackedBandGap.lean#L50-L64
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/TrackedBandGap.lean#L50-L64

module
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_76.hex_21.Def_UnitaryProducts_Spectral_TrackedBandGap
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Paper.exactGap_le_gb (F : ℝ → 𝕄) (hF : ∀ s ∈ Icc (0 : ℝ) 1, (F s).IsHermitian)
    (B : ℝ → Set ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {i j : Fin d}
    (hi : (hF s hs).eigenvalues i ∈ B s) (hj : (hF s hs).eigenvalues j ∉ B s) :
    exactGap F hF B s ≤ |(hF s hs).eigenvalues i-(hF s hs).eigenvalues j| := by sorry
