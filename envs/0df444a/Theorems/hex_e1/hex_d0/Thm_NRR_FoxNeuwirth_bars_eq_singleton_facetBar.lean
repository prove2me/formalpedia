-- Prove2me | Theorems.hex_e1.hex_d0.Thm_NRR_FoxNeuwirth_bars_eq_singleton_facetBar
-- name    : NRR.FoxNeuwirth.bars_eq_singleton_facetBar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:36:04.1825+00:00
-- url     : https://prove2.me/theorems/e1d0abf7-806b-5889-8538-f79a05e45a59
-- title:
--   Fox Neuwirth: bars eq singleton facet Bar
-- statement:
--   The bar set of a codimension-one cell is the singleton containing `facetBar`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ActualCellularBoundary.lean#L135-L140
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/ActualCellularBoundary.lean#L135-L140

import Definitions.hex_39.hex_39.Def_NRR_PrimePolyhedron_FoxNeuwirth_ModPOrbitCycle
import Definitions.hex_79.hex_68.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteAffineZeroCount
import Definitions.hex_7a.hex_30.Def_NRR_PrimePolyhedron_FoxNeuwirth_ActualCellularBoundary
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR
open scoped BigOperators
variable {p : Nat}
open NRR.FoxNeuwirth

theorem NRR.FoxNeuwirth.bars_eq_singleton_facetBar
    (hp : Nat.Prime p) (a : BarredPermutation p)
    (ha : a.dualDimension = p - 2) :
    a.bars = {facetBar hp a ha} := by sorry
