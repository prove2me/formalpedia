-- Prove2me | Theorems.hex_e7.hex_5a.Thm_NRR_FoxNeuwirthOrderComplex_FoxNeuwirthChain_topBoundary_apply_eq_sum_extensionCoefficient
-- name    : NRR.FoxNeuwirthOrderComplex.FoxNeuwirthChain.topBoundary_apply_eq_sum_extensionCoefficient
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:30:50.816301+00:00
-- url     : https://prove2.me/theorems/e75aea16-8f33-5b77-b86c-d15fc4796c6f
-- title:
--   Fox Neuwirth Chain: top Boundary apply eq sum extension Coefficient
-- statement:
--   The boundary coefficient is the sum of the fixed-deletion extension coefficients.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplexChain.lean#L271-L276
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplexChain.lean#L271-L276

import Definitions.hex_30.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexRealization
import Definitions.hex_95.hex_b1.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrientedBoundary
import Definitions.hex_77.hex_58.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexChain
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedSectionVars false
open NRR
open scoped BigOperators
variable {p d : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.FoxNeuwirthChain
noncomputable section

theorem NRR.FoxNeuwirthOrderComplex.FoxNeuwirthChain.topBoundary_apply_eq_sum_extensionCoefficient
    (hp : Nat.Prime p) (target : Simplex p (p - 2)) :
    topBoundary hp target =
      ∑ k : Fin ((p - 2) + 2), extensionCoefficient hp target k := by sorry
