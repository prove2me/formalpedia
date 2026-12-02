-- Prove2me | Theorems.hex_ea.hex_27.Thm_UnitaryProducts_norm_le_sparsity_mul_of_entry_le
-- name    : UnitaryProducts.norm_le_sparsity_mul_of_entry_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:07:29.538698+00:00
-- url     : https://prove2.me/theorems/ea27d4c3-b3b0-5e6a-ac5c-c95a765e7039
-- title:
--   Unitary Products: norm le sparsity mul of entry le
-- statement:
--   **Sparse operator-norm bound**: an `s`-row-sparse Hermitian matrix with entries `≤ c` has
--   `‖A‖ ≤ s c` (§3.1, the bound $\|E\|\le s\|E\|_{\max}$ with $c=\|E\|_{\max}$).
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/Sparse.lean#L140-L146
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/Sparse.lean#L140-L146

module
public import Definitions.hex_f0.hex_19.Def_UnitaryProducts_Approximation_Adiabatic
public import Definitions.hex_95.hex_c1.Def_UnitaryProducts_Evolution_Exponential
public import Definitions.hex_13.hex_5e.Def_UnitaryProducts_Approximation_Sparse
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator NNReal
open NormedSpace Set Finset Matrix
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.norm_le_sparsity_mul_of_entry_le {A : 𝕄} (hA : A.IsHermitian) {s : ℕ} {c : ℝ}
    (hc0 : 0 ≤ c) (hs : RowSparse s A) (hc : ∀ i j, ‖A i j‖ ≤ c) : ‖A‖ ≤ s * c := by sorry
