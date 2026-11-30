-- Prove2me | Theorems.hex_f6.hex_3b.Thm_NRR_FoxNeuwirthOrderComplex_RelativeSubdivisionCylinderCombinatorics_vertex_injective_of_chart_injective
-- name    : NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics.vertex_injective_of_chart_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:22:55.964312+00:00
-- url     : https://prove2.me/theorems/f63b58bf-24f8-5799-83d9-5d77f34f81bb
-- title:
--   Relative Subdivision Cylinder Combinatorics: vertex injective of chart injective
-- statement:
--   Pairwise distinct vertices follow from injectivity of the affine chart.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionCylinderCombinatorics.lean#L317-L328
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionCylinderCombinatorics.lean#L317-L328

import Definitions.hex_5b.hex_4f.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyOperator
import Definitions.hex_58.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionDiameter
import Definitions.hex_a9.hex_3d.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineSubdivisionDeterminant
import Definitions.hex_af.hex_24.Def_NRR_PrimePolyhedron_FoxNeuwirth_RelativeSubdivisionCylinderCombinatorics
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics.vertex_injective_of_chart_injective
    (d : Nat) (q : Cell d) (hchart : Function.Injective (chart d q)) :
    Function.Injective (vertex d q) := by sorry
