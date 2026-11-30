-- Prove2me | Theorems.hex_f8.hex_77.Thm_SphereOddDegree_cylinder_sect_one
-- name    : SphereOddDegree.cylinder_sect_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:13:14.702065+00:00
-- url     : https://prove2.me/theorems/f877f540-07b7-538d-af14-1c0dcf4139fc
-- title:
--   Sphere Odd Degree: cylinder sect one
-- statement:
--   **Endpoint identity (end).** The singular cylinder restricts to `Sing g`
--   along the end inclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/PrismOperator.lean#L209-L215
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/PrismOperator.lean#L209-L215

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

theorem SphereOddDegree.cylinder_sect_one {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (H : ContinuousMap.Homotopy f.hom g.hom) :
    sect X 1 ≫ cylinder H = TopCat.toSSet.map g := by sorry
