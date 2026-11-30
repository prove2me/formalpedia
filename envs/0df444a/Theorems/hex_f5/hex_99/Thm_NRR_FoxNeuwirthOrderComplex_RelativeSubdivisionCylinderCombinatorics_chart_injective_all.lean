-- Prove2me | Theorems.hex_f5.hex_99.Thm_NRR_FoxNeuwirthOrderComplex_RelativeSubdivisionCylinderCombinatorics_chart_injective_all
-- name    : NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics.chart_injective_all
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:21:02.074035+00:00
-- url     : https://prove2.me/theorems/f5994c21-c44b-57ce-9032-b7358905c5f0
-- title:
--   Relative Subdivision Cylinder Combinatorics: chart injective all
-- statement:
--   Every recursive one-step cylinder chart is injective.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionCylinderCombinatorics.lean#L551-L558
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RelativeSubdivisionCylinderCombinatorics.lean#L551-L558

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

theorem NRR.FoxNeuwirthOrderComplex.RelativeSubdivisionCylinderCombinatorics.chart_injective_all :
    ∀ (d : Nat) (q : Cell d), Function.Injective (chart d q)
  := by sorry
