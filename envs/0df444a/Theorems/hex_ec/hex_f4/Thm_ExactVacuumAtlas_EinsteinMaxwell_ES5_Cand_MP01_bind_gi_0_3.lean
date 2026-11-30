-- Prove2me | Theorems.hex_ec.hex_f4.Thm_ExactVacuumAtlas_EinsteinMaxwell_ES5_Cand_MP01_bind_gi_0_3
-- name    : ExactVacuumAtlas.EinsteinMaxwell.ES5.Cand.MP01.bind_gi_0_3
-- status  : Proved
-- author  : @He Wang
-- created : 2026-10-28T13:49:20.626059+00:00
-- url     : https://prove2.me/theorems/ecf4c07c-979a-4bf9-9026-b7c1c85ae8ed
-- title:
--   MP01 (μ = 3, a = 1/2): binding of gi component (0, 3)
-- statement:
--   MP01 (μ = 3, a = 1/2): binding of gi component (0, 3)
--
--   For candidate MP01 (μ = 3, a = 1/2): the transcribed candidate component (candG / candGi / candF, according to gi) (0, 3) equals the normalised closed form (gN / giN / FN) on dom (Set.EqOn).
--
--   **Scope.** Exactly the hypotheses printed in the formal statement.
--
--   **中文摘要** 候选数据分量与规范化闭式在 dom 上相等。
-- source:
--   He Wang, Exact Spacetime Atlas VI: Five-Dimensional Einstein–Maxwell Certificates and Equal-Spin Radial Reduction. Local source, no public repository; commit 4a4048a; Atlas/EinsteinMaxwell/ES5/Cand/MP01/Defs.lean#L402-L407; SHA-256 5e312fea99565a4d89b7e21bb975047b15693166f96fa9be22c1fff2a8445421. Registered definitions: mission/PHYSICS_BOUNDARY.md (§N–§O); literature: R. C. Myers, M. J. Perry, Ann. Phys. 172 (1986) 304; F. R. Tangherlini, Nuovo Cimento 27 (1963) 636.

import Mathlib
import Definitions.hex_f5.hex_b6.Def_Atlas_Core_Basic
import Definitions.hex_ed.hex_34.Def_Atlas_Core_Certificate
import Definitions.hex_de.hex_0e.Def_Atlas_EinsteinMaxwell_Basic
import Definitions.hex_81.hex_92.Def_Atlas_EinsteinMaxwell_D_Basic
import Definitions.hex_0c.hex_69.Def_Atlas_EinsteinMaxwell_ES5_Cand_MP01_Defs
import Definitions.hex_9e.hex_b2.Def_Atlas_EinsteinMaxwell_ES5_Defs
open scoped ContDiff
open ExactVacuumAtlas ExactVacuumAtlas.EinsteinMaxwell ExactVacuumAtlas.EinsteinMaxwell.D
open ExactVacuumAtlas.EinsteinMaxwell.ES5
open ExactVacuumAtlas
open ExactVacuumAtlas.EinsteinMaxwell
open ExactVacuumAtlas.EinsteinMaxwell.ES5
open ExactVacuumAtlas.EinsteinMaxwell.ES5.Cand
open ExactVacuumAtlas.EinsteinMaxwell.ES5.Cand.MP01
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem ExactVacuumAtlas.EinsteinMaxwell.ES5.Cand.MP01.bind_gi_0_3 : Set.EqOn (candGi 0 3) (giN 0 3) dom := by sorry
