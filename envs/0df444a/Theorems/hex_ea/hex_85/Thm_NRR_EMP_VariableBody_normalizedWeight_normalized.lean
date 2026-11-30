-- Prove2me | Theorems.hex_ea.hex_85.Thm_NRR_EMP_VariableBody_normalizedWeight_normalized
-- name    : NRR.EMP.VariableBody.normalizedWeight_normalized
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:30:40.381738+00:00
-- url     : https://prove2.me/theorems/ea85c9ff-f914-5ac0-be1f-906e52d46b26
-- title:
--   Variable Body: normalized Weight normalized
-- statement:
--   The Variable Body construction uses the normalized Weight normalized property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/Basic.lean#L136-L141
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/EMP/VariableBody/Basic.lean#L136-L141

import Definitions.hex_22.hex_e9.Def_NRR_EMP_VariableBody_Phase1Interface
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace
import Definitions.hex_5b.hex_c0.Def_NRR_EMP_NormalizedWeightSelection
import Definitions.hex_23.hex_4e.Def_NRR_EMP_VariableBody_Basic
import Theorems.hex_4f.hex_53.Thm_NRR_EMP_normalizedWeight_normalized

set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR NRR.EMP NRR.EMP.VariableBody

theorem NRR.EMP.VariableBody.normalizedWeight_normalized
    {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ}
    (hA : 0 < A) (hn : 0 < n)
    (C : BodySpace K A) (s : Config n) :
    EMP.WeightNormalized (normalizedWeight hA hn C s) := by sorry
