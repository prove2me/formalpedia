-- Prove2me | Theorems.hex_f7.hex_50.Thm_NRR_FoxNeuwirth_cellularTopCycle_coefficient
-- name    : NRR.FoxNeuwirth.cellularTopCycle_coefficient
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:29:43.363982+00:00
-- url     : https://prove2.me/theorems/f750f847-cfac-5da4-afc6-467a05fdd9dd
-- title:
--   Fox Neuwirth: cellular Top Cycle coefficient
-- statement:
--   The Fox Neuwirth construction uses the cellular Top Cycle coefficient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/CellularCycle.lean#L47-L51
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/CellularCycle.lean#L47-L51

import Definitions.hex_39.hex_39.Def_NRR_PrimePolyhedron_FoxNeuwirth_ModPOrbitCycle
import Definitions.hex_7e.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceZero
import Definitions.hex_ff.hex_48.Def_NRR_PrimePolyhedron_FoxNeuwirth_CellularCycle
set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.FoxNeuwirth

theorem NRR.FoxNeuwirth.cellularTopCycle_coefficient
    (hp : Nat.Prime p) (c : BarredPermutation.TopCell p) :
    (cellularTopCycle hp).coefficient c =
      orientedTopCoefficient (c : BarredPermutation p) := by sorry

attribute [defeq] NRR.FoxNeuwirth.cellularTopCycle_coefficient
