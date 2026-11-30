-- Prove2me | Theorems.hex_fc.hex_fd.Thm_NRR_AffineSubdivisionDeterminant_iterVertexMatrix_zero
-- name    : NRR.AffineSubdivisionDeterminant.iterVertexMatrix_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:15:17.953937+00:00
-- url     : https://prove2.me/theorems/fcfd32e3-d594-4bd9-acb6-4952ea4ba21b
-- title:
--   Affine Subdivision Determinant: iter Vertex Matrix zero
-- statement:
--   The Affine Subdivision Determinant construction uses the iter Vertex Matrix zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineSubdivisionDeterminant.lean#L95-L99
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineSubdivisionDeterminant.lean#L95-L99

import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation
import Definitions.hex_a9.hex_3d.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineSubdivisionDeterminant
set_option autoImplicit true
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree.BarycentricSubdivisionDiameter
open NRR
open NRR.AffineSubdivisionDeterminant
set_option linter.deprecated false

theorem NRR.AffineSubdivisionDeterminant.iterVertexMatrix_zero
    (n : Nat) (rho : Fin 0 → Equiv.Perm (Fin (n + 1))) :
    iterVertexMatrix n 0 rho = 1 := by sorry
