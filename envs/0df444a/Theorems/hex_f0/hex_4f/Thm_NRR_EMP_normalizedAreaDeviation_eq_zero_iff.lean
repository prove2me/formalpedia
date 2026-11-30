-- Prove2me | Theorems.hex_f0.hex_4f.Thm_NRR_EMP_normalizedAreaDeviation_eq_zero_iff
-- name    : NRR.EMP.normalizedAreaDeviation_eq_zero_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:18:46.818357+00:00
-- url     : https://prove2.me/theorems/f04f58fd-30aa-5420-b02c-ba22e0720982
-- title:
--   EMP: normalized Area Deviation eq zero iff
-- statement:
--   A zero of the normalized deviation map is exactly a normalized equal-area weight.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/NormalizedAreaDeviation.lean#L72-L87
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/NormalizedAreaDeviation.lean#L72-L87

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_59.hex_ad.Def_NRR_EMP_AreaVectorTarget
import Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace
import Definitions.hex_65.hex_8a.Def_NRR_EMP_NormalizedAreaDeviation
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}
open NRR.EMP

theorem NRR.EMP.normalizedAreaDeviation_eq_zero_iff
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane)
    (hn : 0 < n) (hs : Function.Injective s)
    (w : EMP.NormalizedWeightSpace n) :
    ((EMP.normalizedAreaDeviation K s hn hs w : EMP.NormalizedWeightSpace n) : Fin n → ℝ) = 0 ↔
      EMP.IsEqualAreaWeight K s w.1 := by sorry
