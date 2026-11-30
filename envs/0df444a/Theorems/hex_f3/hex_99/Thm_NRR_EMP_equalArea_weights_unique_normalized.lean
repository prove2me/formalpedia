-- Prove2me | Theorems.hex_f3.hex_99.Thm_NRR_EMP_equalArea_weights_unique_normalized
-- name    : NRR.EMP.equalArea_weights_unique_normalized
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:37:29.144417+00:00
-- url     : https://prove2.me/theorems/f39963d4-0f22-57c9-807d-fabb78151225
-- title:
--   EMP: equal Area weights unique normalized
-- statement:
--   **Normalization uniqueness.** For a planar convex body `K` and pairwise‑distinct sites `s`,
--   two equal‑area weight vectors that are both *normalized* (`∑ i, w i = 0`) are equal.
--
--   proved from `EMP.equalArea_weights_unique`: writing `w' i = w i + c` and summing over all
--   `i`, normalization gives `0 = 0 + (Fintype.card (Fin n)) • c`, and over a nonempty index set
--   this forces `c = 0`; over an empty index set the weight vectors are trivially equal.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightsUniqueness.lean#L75-L101
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/EqualAreaWeightsUniqueness.lean#L75-L101

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_55.hex_cf.Def_NRR_EMP_EqualAreaWeightCellRigidity
import Definitions.hex_de.hex_91.Def_NRR_EMP_EqualAreaWeightMaxUnion
import Definitions.hex_c0.hex_1b.Def_NRR_EMP_EqualAreaWeightsUniqueness
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}

theorem NRR.EMP.equalArea_weights_unique_normalized
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane)
    (hn : 0 < n) (hs : Function.Injective s)
    {w w' : Fin n → ℝ}
    (hw : EMP.IsEqualAreaWeight K s w)
    (hw' : EMP.IsEqualAreaWeight K s w')
    (hnorm : EMP.WeightNormalized w)
    (hnorm' : EMP.WeightNormalized w') :
    w = w' := by sorry
