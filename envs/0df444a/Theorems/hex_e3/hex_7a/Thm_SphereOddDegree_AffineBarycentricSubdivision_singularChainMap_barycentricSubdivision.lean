-- Prove2me | Theorems.hex_e3.hex_7a.Thm_SphereOddDegree_AffineBarycentricSubdivision_singularChainMap_barycentricSubdivision
-- name    : SphereOddDegree.AffineBarycentricSubdivision.singularChainMap_barycentricSubdivision
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:09:44.166135+00:00
-- url     : https://prove2.me/theorems/e37a3329-3b34-587a-be79-f5415ef7250c
-- title:
--   Affine Barycentric Subdivision: singular Chain Map barycentric Subdivision
-- statement:
--   The Affine Barycentric Subdivision construction uses the singular Chain Map barycentric Subdivision property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionHomotopyFormula.lean#L104-L119
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionHomotopyFormula.lean#L104-L119

import Definitions.hex_50.hex_27.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainMap
import Definitions.hex_5b.hex_4f.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyOperator
import Mathlib
import Definitions.hex_65.hex_e3.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyFormula
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.singularChainMap_barycentricSubdivision (R : Type) [CommRing R]
    {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) (c : singularChainGroup R X n) :
    (singularChainMap R f n).hom ((barycentricSubdivisionLinearMap R X n).hom c)
      = (barycentricSubdivisionLinearMap R Y n).hom ((singularChainMap R f n).hom c) := by sorry
