-- Prove2me | Theorems.hex_ed.hex_36.Thm_NRR_EMP_NormalizedWeightSpace_ext
-- name    : NRR.EMP.NormalizedWeightSpace.ext
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:18:42.620273+00:00
-- url     : https://prove2.me/theorems/ed362132-c8e7-564e-872b-e7d0b5dad674
-- title:
--   Normalized Weight Space: ext
-- statement:
--   The Normalized Weight Space construction uses the ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/NormalizedAreaDeviation.lean#L32-L35
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/NormalizedAreaDeviation.lean#L32-L35

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_59.hex_ad.Def_NRR_EMP_AreaVectorTarget
import Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace
import Definitions.hex_65.hex_8a.Def_NRR_EMP_NormalizedAreaDeviation
import Theorems.hex_01.hex_70.Thm_NRR_Geometry_ConvexBody_ext
attribute [local ext] NRR.Geometry.ConvexBody.ext


set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}
open NRR.EMP
open NRR.EMP.NormalizedWeightSpace

theorem NRR.EMP.NormalizedWeightSpace.ext {u v : EMP.NormalizedWeightSpace n}
    (h : (u : Fin n → ℝ) = (v : Fin n → ℝ)) :
    u = v := by sorry
