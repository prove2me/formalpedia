-- Prove2me | Theorems.hex_f4.hex_fa.Thm_SphereOddDegree_lift_const_comp_iso_inv
-- name    : SphereOddDegree.lift_const_comp_iso_inv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:54:46.376203+00:00
-- url     : https://prove2.me/theorems/f4faded4-f04a-5549-8f41-236dd6e2436f
-- title:
--   Sphere Odd Degree: lift const comp iso inv
-- statement:
--   Key reduction: the product-comparison inverse turns the lifted const-valued
--   section into `Sing` of the lifted topological section.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/PrismOperator.lean#L186-L195
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/PrismOperator.lean#L186-L195

import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Topology.Homotopy.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.Analysis.Convex.StdSimplex
import Definitions.hex_87.hex_ff.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyToChainHomotopy
import Definitions.hex_06.hex_b6.Def_NRR_OddSphereDegree_AlgebraicTopology_PrismOperator
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicTopology Simplicial
open SphereOddDegree

theorem SphereOddDegree.lift_const_comp_iso_inv (X : TopCat.{0}) (j : unitInterval) :
    Limits.prod.lift (𝟙 (TopCat.toSSet.obj X)) (TopCat.toSSet.map (constI X j)) ≫
        (PreservesLimitPair.iso TopCat.toSSet X unitI).inv
      = TopCat.toSSet.map (Limits.prod.lift (𝟙 X) (constI X j)) := by sorry
