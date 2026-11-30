-- Prove2me | Theorems.hex_ee.hex_12.Thm_SphereOddDegree_AffineBarycentricSubdivision_singularChainMap_boundary
-- name    : SphereOddDegree.AffineBarycentricSubdivision.singularChainMap_boundary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:01:28.770749+00:00
-- url     : https://prove2.me/theorems/ee1284d7-52be-5085-9291-404f14ad81b7
-- title:
--   Affine Barycentric Subdivision: singular Chain Map boundary
-- statement:
--   The Affine Barycentric Subdivision construction uses the singular Chain Map boundary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionHomotopyOperator.lean#L39-L45
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionHomotopyOperator.lean#L39-L45

import Definitions.hex_f8.hex_ea.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionCone
import Mathlib
import Definitions.hex_5b.hex_4f.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyOperator
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.singularChainMap_boundary (R : Type) [CommRing R] {X Y : TopCat.{0}}
    (f : X ⟶ Y) (n : ℕ) :
    singularChainMap R f (n + 1) ≫ singularBoundary R Y n
      = singularBoundary R X n ≫ singularChainMap R f n := by sorry
