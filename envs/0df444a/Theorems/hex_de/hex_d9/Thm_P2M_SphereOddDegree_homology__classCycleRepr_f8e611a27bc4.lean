-- Prove2me | Theorems.hex_de.hex_d9.Thm_P2M_SphereOddDegree_homology__classCycleRepr_f8e611a27bc4
-- name    : P2M_SphereOddDegree_homology__classCycleRepr_f8e611a27bc4
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:46:10.638262+00:00
-- url     : https://prove2.me/theorems/ded94a5e-1863-51e8-9306-a1990a9aa84a
-- title:
--   P2 M Sphere Odd Degree homology  class Cycle Repr f8e611a27bc4: P2 M Sphere Odd Degree homology  class Cycle Repr f8e611a27bc4
-- statement:
--   The P2 M Sphere Odd Degree homology  class Cycle Repr f8e611a27bc4 construction uses the P2 M Sphere Odd Degree homology  class Cycle Repr f8e611a27bc4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CohomologyCupProduct.lean#L462-L465
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CohomologyCupProduct.lean#L462-L465

import Definitions.hex_49.hex_1e.Def_NRR_OddSphereDegree_AlgebraicTopology_CochainCupLeibniz
import Mathlib.Algebra.Homology.ConcreteCategory
import Definitions.hex_ac.hex_2d.Def_NRR_OddSphereDegree_AlgebraicTopology_CohomologyCupProduct
set_option autoImplicit true
open CategoryTheory Limits AlgebraicTopology SphereOddDegree.AlexanderWhitney
open SphereOddDegree
noncomputable section

theorem P2M_SphereOddDegree_homology__classCycleRepr_f8e611a27bc4 (X : TopCat.{0}) (n : ℕ) (a : cohomologyZMod2 X n) :
    ((cochainCxZMod2 X).homologyπ n).hom (classCycleRepr X n a) = a := by sorry

alias «SphereOddDegree».«homologyπ_classCycleRepr» := P2M_SphereOddDegree_homology__classCycleRepr_f8e611a27bc4
