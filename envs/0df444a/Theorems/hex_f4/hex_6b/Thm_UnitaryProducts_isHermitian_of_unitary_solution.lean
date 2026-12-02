-- Prove2me | Theorems.hex_f4.hex_6b.Thm_UnitaryProducts_isHermitian_of_unitary_solution
-- name    : UnitaryProducts.isHermitian_of_unitary_solution
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:05:35.974242+00:00
-- url     : https://prove2.me/theorems/f46b7642-0374-5cca-8aa2-87c0c4fa8398
-- title:
--   Unitary Products: is Hermitian of unitary solution
-- statement:
--   A unitary solution of the Schrödinger equation has a Hermitian generator at that time.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/DuhamelIntegral.lean#L51-L62
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/DuhamelIntegral.lean#L51-L62

module
public import Definitions.hex_5d.hex_23.Def_UnitaryProducts_Evolution_DysonSeries
public import Definitions.hex_e8.hex_86.Def_UnitaryProducts_Evolution_DuhamelIntegral
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open Complex Set MeasureTheory NormedSpace
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.isHermitian_of_unitary_solution {U : ℝ → 𝕄} {K : 𝕄} {t : ℝ}
    (hU : HasDerivAt U (-I • (K * U t)) t)
    (hu : ∀ᶠ s in nhds t, star (U s) * U s = 1) : K.IsHermitian := by sorry
