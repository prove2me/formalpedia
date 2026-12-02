-- Prove2me | Theorems.hex_e8.hex_bb.Thm_UnitaryProducts_cfc_argBranch_evol
-- name    : UnitaryProducts.cfc_argBranch_evol
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:05:01.6973+00:00
-- url     : https://prove2.me/theorems/e8bbed03-e38f-5106-bd86-fed1c4402852
-- title:
--   Unitary Products: cfc arg Branch evol
-- statement:
--   Every Hermitian matrix in the window is recovered from its exponential by the branch.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogarithmBranch.lean#L170-L218
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogarithmBranch.lean#L170-L218

module
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set Real UnitaryProducts.Corrector
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.cfc_argBranch_evol [NeZero d] {A : 𝕄} {α r : ℝ} (hr : r < π)
    (hA : A.IsHermitian) (hAn : ‖A - ((-α : ℝ) : ℂ) • 1‖ ≤ r) :
    cfc (argBranch α) (evol A 1) = A := by sorry
