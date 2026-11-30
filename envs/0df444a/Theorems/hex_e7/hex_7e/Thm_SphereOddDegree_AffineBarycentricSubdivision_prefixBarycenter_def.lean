-- Prove2me | Theorems.hex_e7.hex_7e.Thm_SphereOddDegree_AffineBarycentricSubdivision_prefixBarycenter_def
-- name    : SphereOddDegree.AffineBarycentricSubdivision.prefixBarycenter_def
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:22:44.866621+00:00
-- url     : https://prove2.me/theorems/e77ebd8f-47a1-4cbb-a021-66e67485090e
-- title:
--   Affine Barycentric Subdivision: prefix Barycenter def
-- statement:
--   Coordinate formula for `prefixBarycenter`. In words, the `j`-coordinate is
--   `1/(k+1)` if `j` occurs among `π 0, ..., π k`, and `0` otherwise. We keep it as
--   an unfolded `stdSimplex.map` formula because this is the form most useful for
--   later `simp`-based face computations.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AffineBarycentricSubdivision.lean#L60-L64
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AffineBarycentricSubdivision.lean#L60-L64

import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Tactic
import Definitions.hex_e9.hex_b3.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineBarycentricSubdivision
set_option autoImplicit true
open scoped BigOperators
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.prefixBarycenter_def (n : ℕ) (π : Equiv.Perm (Fin (n + 1)))
    (k : Fin (n + 1)) :
    prefixBarycenter n π k =
      stdSimplex.map (S := ℝ) (prefixVertex n π k)
        (stdSimplex.barycenter (X := Fin (k.val + 1)) (𝕜 := ℝ)) := by sorry
