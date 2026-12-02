-- Prove2me | Theorems.hex_ff.hex_15.Thm_UnitaryProducts_Prose_commuting_pieceProduct
-- name    : UnitaryProducts.Prose.commuting_pieceProduct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:49:42.09548+00:00
-- url     : https://prove2.me/theorems/ff15e465-6996-549c-aa9b-ae1a7c21266c
-- title:
--   Prose: commuting piece Product
-- statement:
--   A finite product of commuting samples is the exponential of their sum.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnifiedQuadrature.lean#L35-L47
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/UnifiedQuadrature.lean#L35-L47

module
public import Definitions.hex_6f.hex_41.Def_UnitaryProducts_Prose_SharpnessExpansion
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_52.hex_c1.Def_UnitaryProducts_Prose_UnifiedQuadrature
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory NormedSpace
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.commuting_pieceProduct (A : ℕ → 𝕄) (N : ℕ)
    (hc : ∀ j < N, ∀ k < N, Commute (A j) (A k)) :
    pieceProduct (fun _ ↦ 1) A N = evol (∑ j ∈ Finset.range N, A j) 1 := by sorry
