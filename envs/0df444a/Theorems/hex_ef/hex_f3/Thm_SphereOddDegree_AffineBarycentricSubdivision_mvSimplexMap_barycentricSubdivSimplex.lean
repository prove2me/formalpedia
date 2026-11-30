-- Prove2me | Theorems.hex_ef.hex_f3.Thm_SphereOddDegree_AffineBarycentricSubdivision_mvSimplexMap_barycentricSubdivSimplex
-- name    : SphereOddDegree.AffineBarycentricSubdivision.mvSimplexMap_barycentricSubdivSimplex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:11:19.741514+00:00
-- url     : https://prove2.me/theorems/eff36b0b-65e8-5a47-9d7d-d61cd10e331a
-- title:
--   Affine Barycentric Subdivision: mv Simplex Map barycentric Subdiv Simplex
-- statement:
--   The Affine Barycentric Subdivision construction uses the mv Simplex Map barycentric Subdiv Simplex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/IteratedSubdivisionSmallChains.lean#L15-L19
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/IteratedSubdivisionSmallChains.lean#L15-L19

import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
import Mathlib
import Definitions.hex_f4.hex_dd.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallChains
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Limits
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
variable {X : TopCat.{0}}
set_option linter.deprecated false

theorem SphereOddDegree.AffineBarycentricSubdivision.mvSimplexMap_barycentricSubdivSimplex (n : ℕ) (π : Equiv.Perm (Fin (n + 1)))
    (σ : singularSimplices X n) :
    mvSimplexMap (barycentricSubdivSimplex X n π σ)
      = (mvSimplexMap σ).comp (affineSubdivContinuousMap n π) := by sorry

attribute [defeq] SphereOddDegree.AffineBarycentricSubdivision.mvSimplexMap_barycentricSubdivSimplex
