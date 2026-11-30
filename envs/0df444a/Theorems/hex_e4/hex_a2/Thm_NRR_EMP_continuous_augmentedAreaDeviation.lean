-- Prove2me | Theorems.hex_e4.hex_a2.Thm_NRR_EMP_continuous_augmentedAreaDeviation
-- name    : NRR.EMP.continuous_augmentedAreaDeviation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:49:30.182135+00:00
-- url     : https://prove2.me/theorems/e4a25a92-2f6e-589d-88af-fc0a75abf472
-- title:
--   EMP: continuous augmented Area Deviation
-- statement:
--   The EMP construction uses the continuous augmented Area Deviation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightCoercivity.lean#L176-L196
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightCoercivity.lean#L176-L196

import Mathlib
import Definitions.hex_74.hex_49.Def_NRR_EMP_EqualAreaWeightOutward
import Definitions.hex_65.hex_8a.Def_NRR_EMP_NormalizedAreaDeviation
import Definitions.hex_69.hex_ed.Def_NRR_EMP_EqualAreaWeightCoercivity
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
noncomputable section
open NRR Geometry RealInnerProductSpace
open NRR
open NRR.EMP
variable {n : Nat}

theorem NRR.EMP.continuous_augmentedAreaDeviation
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane)
    (hn : 0 < n) (hs : Function.Injective s) :
    Continuous (augmentedAreaDeviation K s hn hs) := by sorry
