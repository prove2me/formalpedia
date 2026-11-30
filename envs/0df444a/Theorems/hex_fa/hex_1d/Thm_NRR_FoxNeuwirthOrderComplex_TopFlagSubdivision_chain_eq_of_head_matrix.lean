-- Prove2me | Theorems.hex_fa.hex_1d.Thm_NRR_FoxNeuwirthOrderComplex_TopFlagSubdivision_chain_eq_of_head_matrix
-- name    : NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision.chain_eq_of_head_matrix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:46:32.528116+00:00
-- url     : https://prove2.me/theorems/fa1dd0fa-947c-5bfb-b611-e7aaf46290dd
-- title:
--   Top Flag Subdivision: chain eq of head matrix
-- statement:
--   Cast-free core: the subdivision chain value depends only on the head vertex and the
--   bar-difference matrix.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/TopFlagTerminalCancellation.lean#L272-L276
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/TopFlagTerminalCancellation.lean#L272-L276

import Definitions.hex_f0.hex_87.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagSubdivision
import Definitions.hex_ea.hex_97.Def_NRR_PrimePolyhedron_FoxNeuwirth_FacetShuffleEquiv
import Definitions.hex_56.hex_2f.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagTerminalCancellation
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open scoped BigOperators
variable {p d : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision

theorem NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision.chain_eq_of_head_matrix (w w' : Simplex p (p - 1))
    (h0 : w 0 = w' 0)
    (hm : barDifferenceMatrix w = barDifferenceMatrix w') :
    chain w = chain w' := by sorry
