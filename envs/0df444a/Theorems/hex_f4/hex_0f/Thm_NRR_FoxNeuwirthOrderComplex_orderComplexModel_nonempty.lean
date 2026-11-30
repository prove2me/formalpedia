-- Prove2me | Theorems.hex_f4.hex_0f.Thm_NRR_FoxNeuwirthOrderComplex_orderComplexModel_nonempty
-- name    : NRR.FoxNeuwirthOrderComplex.orderComplexModel_nonempty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:30:11.018156+00:00
-- url     : https://prove2.me/theorems/f40f9e29-c24c-516c-8969-3b78c01578dd
-- title:
--   Fox Neuwirth Order Complex: order Complex Model nonempty
-- statement:
--   The order-complex realization produces a compact equivariant configuration model.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplexRealization.lean#L546-L548
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/OrderComplexRealization.lean#L546-L548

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

theorem NRR.FoxNeuwirthOrderComplex.orderComplexModel_nonempty (hp : Nat.Prime p) :
    Nonempty (PrimeConfigurationModel hp) := by sorry
