-- Prove2me | Theorems.hex_e9.hex_8a.Thm_NRR_EMP_VariableBody_isClosed_isNormalizedEqualAreaWeight
-- name    : NRR.EMP.VariableBody.isClosed_isNormalizedEqualAreaWeight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:32:44.115649+00:00
-- url     : https://prove2.me/theorems/e98a1c86-bd81-51fb-82c6-3e1787271be1
-- title:
--   Variable Body: is Closed is Normalized Equal Area Weight
-- statement:
--   **The normalized equal-area relation is closed.** Intersect the closed equal-area relation with
--   the closed normalization locus `∑ i, w i = 0`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/EqualAreaRelation.lean#L67-L85
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/EqualAreaRelation.lean#L67-L85

import Mathlib
import Definitions.hex_fb.hex_f3.Def_NRR_EMP_VariableBody_AreaVector
import Definitions.hex_cd.hex_c9.Def_NRR_EMP_VariableBody_EqualAreaRelation
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR NRR.EMP NRR.EMP.VariableBody
variable {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ}

theorem NRR.EMP.VariableBody.isClosed_isNormalizedEqualAreaWeight
    (hA : 0 < A) :
    IsClosed {
      z : BodySpace K A × Config n × (Fin n → ℝ) |
        IsNormalizedEqualAreaWeight hA z.1 z.2.1 z.2.2
    } := by sorry
