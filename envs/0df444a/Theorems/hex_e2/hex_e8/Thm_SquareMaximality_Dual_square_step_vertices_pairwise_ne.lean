-- Prove2me | Theorems.hex_e2.hex_e8.Thm_SquareMaximality_Dual_square_step_vertices_pairwise_ne
-- name    : SquareMaximality.Dual.square_step_vertices_pairwise_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:18:45.12544+00:00
-- url     : https://prove2.me/theorems/e2e876ca-6cca-5fff-9108-7d467a712025
-- title:
--   Dual: square step vertices pairwise ne
-- statement:
--   The Dual construction uses the square step vertices pairwise ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappSeries.lean#L1259-L1287
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappSeries.lean#L1259-L1287

import Definitions.hex_c2.hex_17.Def_SquareMaximality_Dual_TappResistance
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators

theorem SquareMaximality.Dual.square_step_vertices_pairwise_ne
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (coord : V ↪ Boundary.LatticePoint) (k : ℕ)
    (hk : k < Fintype.card V) (z : Boundary.LatticePoint)
    (hsquare : ContainsUnitSquare G coord z)
    (hcoord : coord ((wordsOnPageOrderIso coord).toEquiv ⟨k, hk⟩) =
      (z.1 + 1, z.2)) :
    ((wordsOnPageOrderIso coord).toEquiv ⟨k, hk⟩ ≠
        unitSquareSWVertex hsquare) ∧
      ((wordsOnPageOrderIso coord).toEquiv ⟨k, hk⟩ ≠
        unitSquareNECornerVertex hsquare) ∧
      unitSquareSWVertex hsquare ≠ unitSquareNECornerVertex hsquare := by sorry
