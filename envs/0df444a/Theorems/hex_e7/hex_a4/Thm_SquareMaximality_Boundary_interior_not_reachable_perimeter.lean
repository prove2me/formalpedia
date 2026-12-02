-- Prove2me | Theorems.hex_e7.hex_a4.Thm_SquareMaximality_Boundary_interior_not_reachable_perimeter
-- name    : SquareMaximality.Boundary.interior_not_reachable_perimeter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:27:12.088617+00:00
-- url     : https://prove2.me/theorems/e7a4a1af-7ff4-5d92-88e4-c1b0142591a5
-- title:
--   Boundary: interior not reachable perimeter
-- statement:
--   An interior vacancy cannot reach any vacant perimeter point.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/King.lean#L144-L151
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/King.lean#L144-L151

import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary

theorem SquareMaximality.Boundary.interior_not_reachable_perimeter
    {R S : ℕ} {V : Finset LatticePoint}
    {p : LatticePoint} (hp : p ∈ interiorVacancies R S V)
    {q : {z // z ∈ V}} (hqPerim : IsPerimeter R S q.1) :
    ¬(kingGraph V).Reachable ⟨p, (mem_interiorVacancies.mp hp).1⟩ q := by sorry
