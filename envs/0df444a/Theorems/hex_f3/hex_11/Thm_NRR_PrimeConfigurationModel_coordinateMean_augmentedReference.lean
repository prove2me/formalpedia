-- Prove2me | Theorems.hex_f3.hex_11.Thm_NRR_PrimeConfigurationModel_coordinateMean_augmentedReference
-- name    : NRR.PrimeConfigurationModel.coordinateMean_augmentedReference
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:18:41.374853+00:00
-- url     : https://prove2.me/theorems/f31119f2-ab75-58d9-a1ec-b62a0fa5936b
-- title:
--   Prime Configuration Model: coordinate Mean augmented Reference
-- statement:
--   The Prime Configuration Model construction uses the coordinate Mean augmented Reference property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/AugmentedReference.lean#L153-L158
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimeModel/AugmentedReference.lean#L153-L158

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

theorem NRR.PrimeConfigurationModel.coordinateMean_augmentedReference
    (M : PrimeConfigurationModel hp) (z : M.Point × SignedInterval) :
    coordinateMean hp.pos (M.augmentedReference z) = (z.2 : ℝ) := by sorry
