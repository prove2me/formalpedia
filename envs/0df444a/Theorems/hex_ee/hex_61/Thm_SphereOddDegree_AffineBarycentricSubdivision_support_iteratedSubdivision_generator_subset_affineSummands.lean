-- Prove2me | Theorems.hex_ee.hex_61.Thm_SphereOddDegree_AffineBarycentricSubdivision_support_iteratedSubdivision_generator_subset_affineSummands
-- name    : SphereOddDegree.AffineBarycentricSubdivision.support_iteratedSubdivision_generator_subset_affineSummands
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:16:35.48084+00:00
-- url     : https://prove2.me/theorems/ee61266a-b5f0-5f43-a4ae-193c30daa896
-- title:
--   Affine Barycentric Subdivision: support iterated Subdivision generator subset affine Summands
-- statement:
--   The Affine Barycentric Subdivision construction uses the support iterated Subdivision generator subset affine Summands property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/IteratedSubdivisionSmallSimplex.lean#L225-L252
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/IteratedSubdivisionSmallSimplex.lean#L225-L252

import Definitions.hex_40.hex_39.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChains
import Definitions.hex_58.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionDiameter
import Definitions.hex_b7.hex_f4.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionIter
import Definitions.hex_71.hex_b9.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularSimplexLebesgueNumber
import Mathlib
import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.deprecated false
open scoped BigOperators
open CategoryTheory AlgebraicTopology Finset
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree.BarycentricSubdivisionDiameter
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
variable {X : TopCat.{0}}

theorem SphereOddDegree.AffineBarycentricSubdivision.support_iteratedSubdivision_generator_subset_affineSummands
    (R : Type) [CommRing R] (n N : ℕ) (σ : singularSimplices X n) :
    barycentricSubdivisionIterLinearMap R X N n (chainGenerator R X n σ)
      ∈ Submodule.span R
          {c | ∃ ρs : Fin N → Equiv.Perm (Fin (n + 1)),
            chainGenerator R X n (affineSummandSimplex n N σ ρs) = c} := by sorry
