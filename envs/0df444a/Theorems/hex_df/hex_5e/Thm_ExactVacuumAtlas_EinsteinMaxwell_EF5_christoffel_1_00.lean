-- Prove2me | Theorems.hex_df.hex_5e.Thm_ExactVacuumAtlas_EinsteinMaxwell_EF5_christoffel_1_00
-- name    : ExactVacuumAtlas.EinsteinMaxwell.EF5.christoffel_1_00
-- status  : Proved
-- author  : @He Wang
-- created : 2026-10-28T13:40:51.099909+00:00
-- url     : https://prove2.me/theorems/df5e6c3a-6a93-41d0-9367-6c7ec81a484f
-- title:
--   EF5 Christoffel symbol Γ^{1}_{00}
-- statement:
--   EF5 Christoffel symbol Γ^{1}_{00}
--
--   For all real μ, β and x ∈ domU5: christoffel (gEF5 μ β) (giEF5 μ β) 1 0 0 x equals the closed form printed in the statement.
--
--   **Scope.** Exactly the hypotheses printed in the formal statement.
--
--   **中文摘要** EF5 Christoffel 符号的闭式（domU5 上）。
-- source:
--   He Wang, Exact Spacetime Atlas VI: Five-Dimensional Einstein–Maxwell Certificates and Equal-Spin Radial Reduction. Local source, no public repository; commit 4a4048a; Atlas/EinsteinMaxwell/EF5/Christoffel.lean#L296-L305; SHA-256 90fe25de2f82753591f0b50b0cfdaf5a2c47dedad5dda3c9dd463afe9ffca4e1. Registered definitions: mission/PHYSICS_BOUNDARY.md (§N–§O); literature: R. C. Myers, M. J. Perry, Ann. Phys. 172 (1986) 304; F. R. Tangherlini, Nuovo Cimento 27 (1963) 636.

import Mathlib
import Definitions.hex_f5.hex_b6.Def_Atlas_Core_Basic
import Definitions.hex_ed.hex_34.Def_Atlas_Core_Certificate
import Definitions.hex_de.hex_0e.Def_Atlas_EinsteinMaxwell_Basic
import Definitions.hex_81.hex_92.Def_Atlas_EinsteinMaxwell_D_Basic
import Definitions.hex_76.hex_a9.Def_Atlas_EinsteinMaxwell_EF5_Defs
open scoped ContDiff
open ExactVacuumAtlas ExactVacuumAtlas.EinsteinMaxwell ExactVacuumAtlas.EinsteinMaxwell.D
open ExactVacuumAtlas.EinsteinMaxwell.EF5
open ExactVacuumAtlas
open ExactVacuumAtlas.EinsteinMaxwell
open ExactVacuumAtlas.EinsteinMaxwell.EF5
set_option maxHeartbeats 80000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
variable (mu beta : ℝ) (x : Pt 5)

theorem ExactVacuumAtlas.EinsteinMaxwell.EF5.christoffel_1_00 (mu beta : ℝ) {x : Pt 5} (hx : x ∈ domU5) :
    christoffel (gEF5 mu beta) (giEF5 mu beta) 1 0 0 x =
    (1 - mu / x 1 ^ 2 + beta / x 1 ^ 4) * (mu / x 1 ^ 3 - 2 * beta / x 1 ^ 5) := by sorry
