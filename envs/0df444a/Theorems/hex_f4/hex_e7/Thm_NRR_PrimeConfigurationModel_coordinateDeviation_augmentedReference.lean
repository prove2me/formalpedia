-- Prove2me | Theorems.hex_f4.hex_e7.Thm_NRR_PrimeConfigurationModel_coordinateDeviation_augmentedReference
-- name    : NRR.PrimeConfigurationModel.coordinateDeviation_augmentedReference
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:18:44.29601+00:00
-- url     : https://prove2.me/theorems/f4e761d7-3ac9-5712-a1bc-76a59f6f7ee6
-- title:
--   Prime Configuration Model: coordinate Deviation augmented Reference
-- statement:
--   The Prime Configuration Model construction uses the coordinate Deviation augmented Reference property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/AugmentedReference.lean#L160-L165
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/AugmentedReference.lean#L160-L165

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

theorem NRR.PrimeConfigurationModel.coordinateDeviation_augmentedReference
    (M : PrimeConfigurationModel hp) (z : M.Point × SignedInterval) :
    coordinateDeviation hp.pos (M.augmentedReference z) = M.scaledReference z.1 := by sorry
