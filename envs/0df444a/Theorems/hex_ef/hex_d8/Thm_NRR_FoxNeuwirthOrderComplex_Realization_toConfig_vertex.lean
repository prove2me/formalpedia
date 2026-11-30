-- Prove2me | Theorems.hex_ef.hex_d8.Thm_NRR_FoxNeuwirthOrderComplex_Realization_toConfig_vertex
-- name    : NRR.FoxNeuwirthOrderComplex.Realization.toConfig_vertex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:30:09.050141+00:00
-- url     : https://prove2.me/theorems/efd893ec-744e-552f-90d5-d7cac0b1f770
-- title:
--   Realization: to Config vertex
-- statement:
--   The barycentric map agrees with the canonical configuration at every order-complex vertex.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplexRealization.lean#L492-L503
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplexRealization.lean#L492-L503

import Mathlib
import Definitions.hex_5d.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplex
import Definitions.hex_fc.hex_48.Def_NRR_PrimePolyhedron_FoxNeuwirth_CanonicalConfiguration
import Definitions.hex_0d.hex_fc.Def_NRR_PrimeModel_Model
import Definitions.hex_30.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexRealization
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
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.Realization

theorem NRR.FoxNeuwirthOrderComplex.Realization.toConfig_vertex (c : BarredPermutation p) :
    toConfig (vertex c) = c.canonicalConfig := by sorry
