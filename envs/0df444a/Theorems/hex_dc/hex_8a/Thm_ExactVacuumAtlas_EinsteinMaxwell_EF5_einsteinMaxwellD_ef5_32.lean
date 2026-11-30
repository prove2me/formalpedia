-- Prove2me | Theorems.hex_dc.hex_8a.Thm_ExactVacuumAtlas_EinsteinMaxwell_EF5_einsteinMaxwellD_ef5_32
-- name    : ExactVacuumAtlas.EinsteinMaxwell.EF5.einsteinMaxwellD_ef5_32
-- status  : Proved
-- author  : @He Wang
-- created : 2026-10-28T13:47:06.109608+00:00
-- url     : https://prove2.me/theorems/dc8afa9d-bfd9-42a7-96ba-b79f31351d8c
-- title:
--   EF5 Einstein–Maxwell residual E_{32}
-- statement:
--   EF5 Einstein–Maxwell residual E_{32}
--
--   For all real μ, β, Q and x ∈ domU5: einsteinMaxwellD (gEF5 μ β) (giEF5 μ β) (faraday5 Q) 3 2 x equals the closed form printed in the statement (a multiple of 3β − Q² or 0).
--
--   **Scope.** Exactly the hypotheses printed in the formal statement.
--
--   **中文摘要** EF5 Einstein–Maxwell 残差分量闭式。
-- source:
--   He Wang, Exact Spacetime Atlas VI: Five-Dimensional Einstein–Maxwell Certificates and Equal-Spin Radial Reduction. Local source, no public repository; commit 4a4048a; Atlas/EinsteinMaxwell/EF5/EinsteinMaxwellEF5.lean#L563-L573; SHA-256 7d26c41e4b3fd19f383626d85f6a9ed218b2e2f2e7e727ac994cb3ce596b77ed. Registered definitions: mission/PHYSICS_BOUNDARY.md (§N–§O); literature: R. C. Myers, M. J. Perry, Ann. Phys. 172 (1986) 304; F. R. Tangherlini, Nuovo Cimento 27 (1963) 636.

import Mathlib
import Definitions.hex_f5.hex_b6.Def_Atlas_Core_Basic
import Definitions.hex_ed.hex_34.Def_Atlas_Core_Certificate
import Definitions.hex_de.hex_0e.Def_Atlas_EinsteinMaxwell_Basic
import Definitions.hex_81.hex_92.Def_Atlas_EinsteinMaxwell_D_Basic
import Definitions.hex_76.hex_a9.Def_Atlas_EinsteinMaxwell_EF5_Defs
import Definitions.hex_2e.hex_f4.Def_Atlas_EinsteinMaxwell_EF5_EinsteinMaxwellEF5
import Definitions.hex_b2.hex_fd.Def_Atlas_EinsteinMaxwell_EF5_RicciOffDiag
open scoped ContDiff
open ExactVacuumAtlas ExactVacuumAtlas.EinsteinMaxwell ExactVacuumAtlas.EinsteinMaxwell.D
open ExactVacuumAtlas.EinsteinMaxwell.EF5
open ExactVacuumAtlas
open ExactVacuumAtlas.EinsteinMaxwell
open ExactVacuumAtlas.EinsteinMaxwell.EF5
set_option maxHeartbeats 400000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable (mu beta Q : ℝ)

theorem ExactVacuumAtlas.EinsteinMaxwell.EF5.einsteinMaxwellD_ef5_32 {x : Pt 5} (hx : x ∈ domU5) :
    einsteinMaxwellD (gEF5 mu beta) (giEF5 mu beta) (faraday5 Q) 3 2 x =
      (3 * beta - Q ^ 2) * emFactorEF5 mu beta x 3 2 := by sorry
