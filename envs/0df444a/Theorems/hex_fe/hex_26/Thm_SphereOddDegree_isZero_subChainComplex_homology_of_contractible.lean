-- Prove2me | Theorems.hex_fe.hex_26.Thm_SphereOddDegree_isZero_subChainComplex_homology_of_contractible
-- name    : SphereOddDegree.isZero_subChainComplex_homology_of_contractible
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:04:00.41129+00:00
-- url     : https://prove2.me/theorems/fe268bae-5b77-5ed1-9dff-3f95746def78
-- title:
--   Sphere Odd Degree: is Zero sub Chain Complex homology of contractible
-- statement:
--   The Sphere Odd Degree construction uses the is Zero sub Chain Complex homology of contractible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SubChainSubspaceBridge.lean#L179-L183
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SubChainSubspaceBridge.lean#L179-L183

import Definitions.hex_5b.hex_c2.Def_NRR_OddSphereDegree_AlgebraicTopology_MayerVietoris
import Definitions.hex_65.hex_e3.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyFormula
import Definitions.hex_2a.hex_59.Def_NRR_OddSphereDegree_BallBoundaryLES
import Definitions.hex_7a.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_SubChainSubspaceBridge
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open SphereOddDegree.AffineBarycentricSubdivision
noncomputable section
open SphereOddDegree
variable {R : Type} [CommRing R] {X : TopCat.{0}}

theorem SphereOddDegree.isZero_subChainComplex_homology_of_contractible
    (X : TopCat.{0}) (S : Set X) [ContractibleSpace S] (n : ℕ) (hn : 1 ≤ n) :
    IsZero ((subChainComplex ℤ X S).homology n) := by sorry
