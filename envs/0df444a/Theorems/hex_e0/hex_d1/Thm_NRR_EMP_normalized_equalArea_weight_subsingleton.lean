-- Prove2me | Theorems.hex_e0.hex_d1.Thm_NRR_EMP_normalized_equalArea_weight_subsingleton
-- name    : NRR.EMP.normalized_equalArea_weight_subsingleton
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:28:51.78885+00:00
-- url     : https://prove2.me/theorems/e0d1847e-deb9-532b-9108-60910b41e433
-- title:
--   EMP: normalized equal Area weight subsingleton
-- statement:
--   **Uniqueness of normalized equal‑area weights.** The subtype of weight vectors that are
--   simultaneously equal‑area and normalized is a subsingleton: any two of its elements are equal.
--   This packages the normalized uniqueness theorem
--   `EMP.equalArea_weights_unique_normalized`. The hypothesis `hn : 0 < n` is retained to match
--   the required public API signature, even though this particular proof does not use it.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/NormalizedWeightSelection.lean#L37-L44
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/NormalizedWeightSelection.lean#L37-L44

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_c0.hex_1b.Def_NRR_EMP_EqualAreaWeightsUniqueness
import Definitions.hex_d9.hex_19.Def_NRR_EMP_NormalizedWeights
import Definitions.hex_5b.hex_c0.Def_NRR_EMP_NormalizedWeightSelection
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}

theorem NRR.EMP.normalized_equalArea_weight_subsingleton
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane)
    (hn : 0 < n) (hs : Function.Injective s) :
    Subsingleton (EMP.NormalizedEqualAreaWeight K s) := by sorry
