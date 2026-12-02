-- Prove2me | Theorems.hex_df.hex_7f.Thm_UnitaryProducts_Prose_local_residual_at_sample
-- name    : UnitaryProducts.Prose.local_residual_at_sample
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:03:44.623544+00:00
-- url     : https://prove2.me/theorems/df7f0ee0-a9ab-5d3c-b8c7-8134cca35d6c
-- title:
--   Prose: local residual at sample
-- statement:
--   The residual subtracts the frozen corrector equation from the Hamiltonian difference.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ResidualAlgebra.lean#L32-L36
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/ResidualAlgebra.lean#L32-L36

module
public import Mathlib
public import Definitions.hex_30.hex_7e.Def_UnitaryProducts_Prose_ResidualAlgebra
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.local_residual_at_sample (K K₀ Y Yd : 𝕄) :
    K - K₀ - Yd - I • (K * Y - Y * K₀) =
      (K - K₀) - (Yd + I • (K₀ * Y - Y * K₀)) - I • ((K - K₀) * Y) := by sorry
