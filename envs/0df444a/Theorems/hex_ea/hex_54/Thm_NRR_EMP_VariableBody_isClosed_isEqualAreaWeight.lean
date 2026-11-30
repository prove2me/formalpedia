-- Prove2me | Theorems.hex_ea.hex_54.Thm_NRR_EMP_VariableBody_isClosed_isEqualAreaWeight
-- name    : NRR.EMP.VariableBody.isClosed_isEqualAreaWeight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:32:43.497716+00:00
-- url     : https://prove2.me/theorems/ea545348-f29d-5e33-8765-deada0c710b6
-- title:
--   Variable Body: is Closed is Equal Area Weight
-- statement:
--   **The equal-area relation is closed.** The set of triples `(C, s, w)` for which `w` is an
--   equal-area weight for `s` in `C` is closed, being the finite intersection over the sites of the zero
--   sets of the continuous functions `areaVec hA C s w i - targetArea C n`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/EqualAreaRelation.lean#L46-L63
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/EqualAreaRelation.lean#L46-L63

import Mathlib
import Definitions.hex_fb.hex_f3.Def_NRR_EMP_VariableBody_AreaVector
import Definitions.hex_cd.hex_c9.Def_NRR_EMP_VariableBody_EqualAreaRelation
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR NRR.EMP NRR.EMP.VariableBody
variable {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ}

theorem NRR.EMP.VariableBody.isClosed_isEqualAreaWeight
    (hA : 0 < A) :
    IsClosed {
      z : BodySpace K A × Config n × (Fin n → ℝ) |
        IsEqualAreaWeight hA z.1 z.2.1 z.2.2
    } := by sorry
