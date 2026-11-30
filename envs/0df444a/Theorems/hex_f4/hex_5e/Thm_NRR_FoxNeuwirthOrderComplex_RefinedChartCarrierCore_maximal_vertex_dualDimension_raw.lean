-- Prove2me | Theorems.hex_f4.hex_5e.Thm_NRR_FoxNeuwirthOrderComplex_RefinedChartCarrierCore_maximal_vertex_dualDimension_raw
-- name    : NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierCore.maximal_vertex_dualDimension_raw
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:19:40.637276+00:00
-- url     : https://prove2.me/theorems/f45e813f-5dde-575d-b474-49efee5f7bf1
-- title:
--   Refined Chart Carrier Core: maximal vertex dual Dimension raw
-- statement:
--   The raw maximal-simplex index records the dual dimension of its barred-permutation vertex.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedChartCarrierCore.lean#L43-L48
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedChartCarrierCore.lean#L43-L48

import Definitions.hex_02.hex_f5.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineBarycentricSubdivisionCarrier
import Definitions.hex_e5.hex_45.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagClassification
import Definitions.hex_17.hex_bb.Def_NRR_PrimePolyhedron_FoxNeuwirth_SubdivisionCharts
import Definitions.hex_c2.hex_83.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedAffineMap
import Definitions.hex_c8.hex_20.Def_NRR_PrimePolyhedron_FoxNeuwirth_PrimeOrbitCycle
import Definitions.hex_44.hex_21.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedChartCarrierCore
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierCore
open MaximalFlagCode
variable {p : Nat}

theorem NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierCore.maximal_vertex_dualDimension_raw
    (hp : Nat.Prime p) (s : Simplex p (p - 1))
    (i : Fin (p - 1 + 1)) :
    (s i).dualDimension = (stageIndex hp i).1 := by sorry
