-- Prove2me | Theorems.hex_dd.hex_ed.Thm_ExactVacuumAtlas_EinsteinMaxwell_KN_pd_g_1_0_0
-- name    : ExactVacuumAtlas.EinsteinMaxwell.KN.pd_g_1_0_0
-- status  : Proved
-- author  : @He Wang
-- created : 2026-10-21T01:44:45.903478+00:00
-- url     : https://prove2.me/theorems/dded7141-bc50-4eb8-a1b1-8e0e49e78f6f
-- title:
--   KN metric derivative ∂_1 g_{00}
-- statement:
--   KN metric derivative ∂_1 g_{00}
--
--   Closed form of pd 1 (gKN M a Q 0 0) where Σ, Δ, sin θ ≠ 0.
--
--   **Scope.** Exactly the hypotheses printed in the formal statement.
--
--   **中文摘要** KN 度规偏导闭式。
-- source:
--   He Wang, Exact Spacetime Atlas IV: Certified Einstein–Maxwell Backgrounds and First Variations. Local source, no public repository; commit 543904bfcfa3bb169f43fc4d9dbd569999b71886; Atlas/EinsteinMaxwell/KN/Tables.lean#L160-L165; SHA-256 82a10a4f76cd734d52eeb263411fc37d6c5cd44401612f53bdcd45891d6d7739. Registered definitions and literature: mission/PHYSICS_BOUNDARY.md (§H–§J); Müller–Grave arXiv:0904.4184; Newman et al., J. Math. Phys. 6 (1965) 918.

import Mathlib
import Definitions.hex_f5.hex_b6.Def_Atlas_Core_Basic
import Definitions.hex_8d.hex_6d.Def_Atlas_Core_Lift
import Definitions.hex_de.hex_0e.Def_Atlas_EinsteinMaxwell_Basic
import Definitions.hex_9c.hex_57.Def_Atlas_EinsteinMaxwell_KN_Defs
import Definitions.hex_e9.hex_7c.Def_Atlas_EinsteinMaxwell_KN_Domain
import Definitions.hex_93.hex_0f.Def_Atlas_Kerr_InAtoms
open Real
open ExactVacuumAtlas
open scoped ContDiff
open ExactVacuumAtlas.Kerr.In (Ui Wi)
open ExactVacuumAtlas
open ExactVacuumAtlas.EinsteinMaxwell
open ExactVacuumAtlas.EinsteinMaxwell.KN
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable (M a Q : ℝ)

theorem ExactVacuumAtlas.EinsteinMaxwell.KN.pd_g_1_0_0 (x : Pt 4) (hS : x 1 ^ 2 + a ^ 2 * cos (x 2) ^ 2 ≠ 0) (hD : x 1 ^ 2 - 2 * M * x 1 + a ^ 2 + Q ^ 2 ≠ 0) (hs : sin (x 2) ≠ 0) :
    pd 1 (gKN M a Q 0 0) x = ((-4:ℝ) * M) * (x 1) ^ 2 * Ui a (x 1) (x 2) ^ 2 + ((2:ℝ) * M) * Ui a (x 1) (x 2) + ((-2:ℝ) * a^2) * (x 1) * sin (x 2) ^ 2 * Ui a (x 1) (x 2) ^ 2 + ((2:ℝ) * a^2) * (x 1) * Ui a (x 1) (x 2) ^ 2 + ((2:ℝ) * Q^2) * (x 1) * Ui a (x 1) (x 2) ^ 2 + ((2:ℝ)) * (x 1) ^ 3 * Ui a (x 1) (x 2) ^ 2 + ((-2:ℝ)) * (x 1) * Ui a (x 1) (x 2) := by sorry
