-- Prove2me | Theorems.hex_f8.hex_05.Thm_NRR_FoxNeuwirthOrderComplex_SimplicialChain_relabel_mul
-- name    : NRR.FoxNeuwirthOrderComplex.SimplicialChain.relabel_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:31:05.128981+00:00
-- url     : https://prove2.me/theorems/f8052588-d760-5801-a2be-e3764c4a5186
-- title:
--   Simplicial Chain: relabel mul
-- statement:
--   Relabelling is a left action on chains.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplexChain.lean#L160-L166
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplexChain.lean#L160-L166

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
open NRR.FoxNeuwirthOrderComplex.SimplicialChain
noncomputable section
variable {R : Type*} [CommRing R]

theorem NRR.FoxNeuwirthOrderComplex.SimplicialChain.relabel_mul
    (sigma tau : Equiv.Perm (Fin p))
    (chain : SimplicialChain R p d) :
    relabel (sigma * tau) chain = relabel sigma (relabel tau chain) := by sorry
