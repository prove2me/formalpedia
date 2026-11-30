-- Prove2me | Theorems.hex_fe.hex_24.Thm_NRR_foxNeuwirthTopCellModel_nonempty
-- name    : NRR.foxNeuwirthTopCellModel_nonempty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:26:18.740953+00:00
-- url     : https://prove2.me/theorems/fe24d7ba-0c2b-5a9d-aef5-fe44cbe1fb97
-- title:
--   NRR: fox Neuwirth Top Cell Model nonempty
-- statement:
--   The construction gives a concrete compact prime configuration model for every prime.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/TopCellModel.lean#L316-L319
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/TopCellModel.lean#L316-L319

import Mathlib
import Definitions.hex_fc.hex_48.Def_NRR_PrimePolyhedron_FoxNeuwirth_CanonicalConfiguration
import Definitions.hex_1c.hex_c5.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopCells
import Definitions.hex_0d.hex_fc.Def_NRR_PrimeModel_Model
import Definitions.hex_48.hex_49.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopCellModel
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
variable {p : ℕ}

theorem NRR.foxNeuwirthTopCellModel_nonempty
    (hp : Nat.Prime p) :
    Nonempty (PrimeConfigurationModel hp) := by sorry
