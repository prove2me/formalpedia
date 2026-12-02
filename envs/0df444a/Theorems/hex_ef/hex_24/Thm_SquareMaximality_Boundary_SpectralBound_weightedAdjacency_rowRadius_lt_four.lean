-- Prove2me | Theorems.hex_ef.hex_24.Thm_SquareMaximality_Boundary_SpectralBound_weightedAdjacency_rowRadius_lt_four
-- name    : SquareMaximality.Boundary.SpectralBound.weightedAdjacency_rowRadius_lt_four
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:45:44.758654+00:00
-- url     : https://prove2.me/theorems/ef24bbe9-72fb-50ce-9857-8b592597468c
-- title:
--   Spectral Bound: weighted Adjacency row Radius lt four
-- statement:
--   The Spectral Bound construction uses the weighted Adjacency row Radius lt four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SpectralBound.lean#L180-L213
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SpectralBound.lean#L180-L213

import Definitions.hex_7a.hex_a8.Def_SquareMaximality_Boundary_DeterminantSeries
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Definitions.hex_14.hex_4e.Def_SquareMaximality_Boundary_SpectralBound
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open SquareMaximality.Boundary.SpectralBound
open ClosedWalk
open WithLp
open scoped BigOperators

theorem SquareMaximality.Boundary.SpectralBound.weightedAdjacency_rowRadius_lt_four
    {R S : ℕ} {U : Finset LatticePoint}
    (hU : U ⊆ faceIndices R S) (z : {p // p ∈ U}) :
    ∑ w ∈ Finset.univ.erase z, ‖weightedAdjacency R U z w‖ < 4 := by sorry
