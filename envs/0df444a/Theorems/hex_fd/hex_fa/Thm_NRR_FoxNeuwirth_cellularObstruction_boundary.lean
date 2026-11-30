-- Prove2me | Theorems.hex_fd.hex_fa.Thm_NRR_FoxNeuwirth_cellularObstruction_boundary
-- name    : NRR.FoxNeuwirth.cellularObstruction_boundary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:29:54.5069+00:00
-- url     : https://prove2.me/theorems/fdfad54c-04c9-5b01-bcb7-949e7c3aff1a
-- title:
--   Fox Neuwirth: cellular Obstruction boundary
-- statement:
--   The Fox Neuwirth construction uses the cellular Obstruction boundary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/CellularCycle.lean#L74-L78
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/CellularCycle.lean#L74-L78

import Definitions.hex_39.hex_39.Def_NRR_PrimePolyhedron_FoxNeuwirth_ModPOrbitCycle
import Definitions.hex_7e.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceZero
import Definitions.hex_ff.hex_48.Def_NRR_PrimePolyhedron_FoxNeuwirth_CellularCycle
set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.FoxNeuwirth

theorem NRR.FoxNeuwirth.cellularObstruction_boundary
    (hp : Nat.Prime p) (a : BarredPermutation p)
    (s : (cellularObstruction hp).cycle.FacetOrbit) :
    (cellularObstruction hp).cycle.boundaryCoefficient a s = 0 := by sorry
