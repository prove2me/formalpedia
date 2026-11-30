-- Prove2me | Theorems.hex_e1.hex_2c.Thm_NRR_FoxNeuwirthOrderComplex_TopFlagSubdivision_liftedTerminalChain_eq_of_terminalSource
-- name    : NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision.liftedTerminalChain_eq_of_terminalSource
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:46:32.888451+00:00
-- url     : https://prove2.me/theorems/e12cfa5d-abd8-5150-8097-a591252c57f8
-- title:
--   Top Flag Subdivision: lifted Terminal Chain eq of terminal Source
-- statement:
--   Any two terminal sources of the same target flag carry the same transported chain value:
--   their initial faces agree (both restrict to `target`) and their final vertices are top cells, so
--   the subdivision coefficient is independent of the terminal source.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/TopFlagTerminalCancellation.lean#L298-L372
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/TopFlagTerminalCancellation.lean#L298-L372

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

theorem NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision.liftedTerminalChain_eq_of_terminalSource
    (hp : Nat.Prime p) (target : Simplex p (p - 2))
    (u v : TerminalSource hp target) :
    liftedTerminalChain hp u.1 = liftedTerminalChain hp v.1 := by sorry
