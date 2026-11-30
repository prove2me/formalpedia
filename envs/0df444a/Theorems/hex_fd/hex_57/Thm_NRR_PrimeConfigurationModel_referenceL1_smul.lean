-- Prove2me | Theorems.hex_fd.hex_57.Thm_NRR_PrimeConfigurationModel_referenceL1_smul
-- name    : NRR.PrimeConfigurationModel.referenceL1_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:18:24.111178+00:00
-- url     : https://prove2.me/theorems/fd57bdac-955c-5704-aac3-f966cd9e732f
-- title:
--   Prime Configuration Model: reference L1 smul
-- statement:
--   The Prime Configuration Model construction uses the reference L1 smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/AugmentedReference.lean#L40-L49
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/AugmentedReference.lean#L40-L49

import Definitions.hex_09.hex_04.Def_NRR_PrimeModel_BoundaryOrthants
import Definitions.hex_f5.hex_a3.Def_NRR_PrimeModel_AugmentedReference
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR
variable {p : ℕ} {hp : Nat.Prime p}
open NRR.PrimeConfigurationModel

theorem NRR.PrimeConfigurationModel.referenceL1_smul
    (M : PrimeConfigurationModel hp)
    (g : PrimeSymmetry hp) (x : M.Point) :
    M.referenceL1 (g • x) = M.referenceL1 x := by sorry
