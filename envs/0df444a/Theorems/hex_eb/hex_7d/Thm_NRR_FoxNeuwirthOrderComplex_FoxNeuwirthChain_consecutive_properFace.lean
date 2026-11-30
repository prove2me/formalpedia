-- Prove2me | Theorems.hex_eb.hex_7d.Thm_NRR_FoxNeuwirthOrderComplex_FoxNeuwirthChain_consecutive_properFace
-- name    : NRR.FoxNeuwirthOrderComplex.FoxNeuwirthChain.consecutive_properFace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:31:09.533243+00:00
-- url     : https://prove2.me/theorems/eb7de1d4-56f8-5ac3-b19d-0d8bb45fc252
-- title:
--   Fox Neuwirth Chain: consecutive proper Face
-- statement:
--   Consecutive vertices of a maximal flag are properly comparable.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplexChain.lean#L241-L244
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplexChain.lean#L241-L244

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

theorem NRR.FoxNeuwirthOrderComplex.FoxNeuwirthChain.consecutive_properFace
    (s : Simplex p (p - 1)) (k : Fin (p - 1)) :
    ProperFace (s k.castSucc) (s k.succ) := by sorry
