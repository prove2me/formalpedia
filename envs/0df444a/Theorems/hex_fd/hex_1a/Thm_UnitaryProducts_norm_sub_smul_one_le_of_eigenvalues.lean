-- Prove2me | Theorems.hex_fd.hex_1a.Thm_UnitaryProducts_norm_sub_smul_one_le_of_eigenvalues
-- name    : UnitaryProducts.norm_sub_smul_one_le_of_eigenvalues
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:15:41.114217+00:00
-- url     : https://prove2.me/theorems/fd1a56e4-d4e9-5709-8d91-d009b75166e0
-- title:
--   Unitary Products: norm sub smul one le of eigenvalues
-- statement:
--   **The spectral width bounds the shifted norm.**  A Hermitian `H` with eigenvalues in
--   `[m, m + w]` is within `w/2` of `(m + w/2)·1`.  (`0 ≤ w` is needed only for `d = 0`, where the
--   eigenvalue hypothesis is vacuous.)
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/Commutator.lean#L95-L103
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/Commutator.lean#L95-L103

module
public import Definitions.hex_41.hex_95.Def_UnitaryProducts_Corrector_ExponentialAverage
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Definitions.hex_72.hex_7e.Def_UnitaryProducts_Corrector_Commutator
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set UnitaryProducts.Corrector
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.norm_sub_smul_one_le_of_eigenvalues {H : 𝕄} (hH : H.IsHermitian) {m w : ℝ}
    (hw0 : 0 ≤ w) (hev : ∀ i, hH.eigenvalues i ∈ Icc m (m + w)) :
    ‖H - (((m + w / 2 : ℝ)) : ℂ) • 1‖ ≤ w / 2 := by sorry
