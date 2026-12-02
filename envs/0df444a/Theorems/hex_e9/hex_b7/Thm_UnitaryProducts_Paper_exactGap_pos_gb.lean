-- Prove2me | Theorems.hex_e9.hex_b7.Thm_UnitaryProducts_Paper_exactGap_pos_gb
-- name    : UnitaryProducts.Paper.exactGap_pos_gb
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:32:43.309933+00:00
-- url     : https://prove2.me/theorems/e9b7b996-f212-5e56-8026-cad4101af55a
-- title:
--   Paper: exact Gap pos gb
-- statement:
--   On a band of `m` eigenvalues that leaves an eigenvalue outside at every `s`, the exact gap
--   is positive on `[0,1]`: the positivity clause of `jrsCoefficientTracked` for $g = \Gamma$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/TrackedBandGap.lean#L68-L89
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Spectral/TrackedBandGap.lean#L68-L89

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

theorem UnitaryProducts.Paper.exactGap_pos_gb (F : ℝ → 𝕄) (hF : ∀ s ∈ Icc (0 : ℝ) 1, (F s).IsHermitian)
    (m : ℕ) (B : ℝ → Set ℝ) (hband : (band F hF m B).1)
    (hout : ∀ s (hs : s ∈ Icc (0 : ℝ) 1), ∃ i, (hF s hs).eigenvalues i ∉ B s) :
    ∀ s ∈ Icc (0 : ℝ) 1, 0 < exactGap F hF B s := by sorry
