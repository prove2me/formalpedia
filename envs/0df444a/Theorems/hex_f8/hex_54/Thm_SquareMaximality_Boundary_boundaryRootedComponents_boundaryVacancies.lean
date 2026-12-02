-- Prove2me | Theorems.hex_f8.hex_54.Thm_SquareMaximality_Boundary_boundaryRootedComponents_boundaryVacancies
-- name    : SquareMaximality.Boundary.boundaryRootedComponents_boundaryVacancies
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:25:04.439288+00:00
-- url     : https://prove2.me/theorems/f854d21e-ddf5-5d63-90ff-57b085dd36bb
-- title:
--   Boundary: boundary Rooted Components boundary Vacancies
-- statement:
--   The union of king components which meet the perimeter automatically
--   satisfies the run-component hypothesis required by the sliding injection.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/KingRuns.lean#L334-L345
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/KingRuns.lean#L334-L345

import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King
import Definitions.hex_80.hex_50.Def_SquareMaximality_Boundary_SlidingInjection
import Definitions.hex_ea.hex_c8.Def_SquareMaximality_Boundary_KingRuns
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows

theorem SquareMaximality.Boundary.boundaryRootedComponents_boundaryVacancies
    {R S : ℕ} {V : Finset LatticePoint} (hV : V ⊆ grid R S) :
    BoundaryRootedComponents R S (boundaryVacancies R S V) := by sorry
