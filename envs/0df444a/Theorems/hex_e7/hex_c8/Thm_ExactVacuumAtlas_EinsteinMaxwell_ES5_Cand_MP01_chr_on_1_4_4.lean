-- Prove2me | Theorems.hex_e7.hex_c8.Thm_ExactVacuumAtlas_EinsteinMaxwell_ES5_Cand_MP01_chr_on_1_4_4
-- name    : ExactVacuumAtlas.EinsteinMaxwell.ES5.Cand.MP01.chr_on_1_4_4
-- status  : Proved
-- author  : @He Wang
-- created : 2026-10-28T13:50:56.240158+00:00
-- url     : https://prove2.me/theorems/e7c805c7-7ea7-4ebe-9a23-b0a2802859f9
-- title:
--   MP01 (μ = 3, a = 1/2): Christoffel table entry Γ^{1}_{44}
-- statement:
--   MP01 (μ = 3, a = 1/2): Christoffel table entry Γ^{1}_{44}
--
--   Generated table lemma for candidate MP01 (μ = 3, a = 1/2): christoffel gN giN 1 4 4 equals an explicit function of (r, u) (liftRU) on dom (Set.EqOn); gN, giN are the normalised closed forms bound to candG, candGi by bind_g/bind_gi.
--
--   **Scope.** Exactly the hypotheses printed in the formal statement.
--
--   **中文摘要** 候选的 Christoffel 表项（dom 上 EqOn）。
-- source:
--   He Wang, Exact Spacetime Atlas VI: Five-Dimensional Einstein–Maxwell Certificates and Equal-Spin Radial Reduction. Local source, no public repository; commit 4a4048a; Atlas/EinsteinMaxwell/ES5/Cand/MP01/Chr.lean#L604-L609; SHA-256 579852ad501dc5fb127d39ea1568832e6df93c261cf0e4bd33e2fe75f3430707. Registered definitions: mission/PHYSICS_BOUNDARY.md (§N–§O); literature: R. C. Myers, M. J. Perry, Ann. Phys. 172 (1986) 304; F. R. Tangherlini, Nuovo Cimento 27 (1963) 636.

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

theorem ExactVacuumAtlas.EinsteinMaxwell.ES5.Cand.MP01.chr_on_1_4_4 :
    Set.EqOn (christoffel gN giN 1 4 4) (liftRU (fun r u => ((256:ℝ) * r ^ 8 * u + (-256:ℝ) * r ^ 8 + (-512:ℝ) * r ^ 6 * u + (512:ℝ) * r ^ 6 + (192:ℝ) * r ^ 4 * u ^ 2 + (-672:ℝ) * r ^ 4 * u + (480:ℝ) * r ^ 4 + (-480:ℝ) * r ^ 2 * u ^ 2 + (928:ℝ) * r ^ 2 * u + (-448:ℝ) * r ^ 2 + (12:ℝ) * u ^ 2 + (-23:ℝ) * u + (11:ℝ)) / ((4:ℝ) * fS r ^ 3 * r) : ℝ → ℝ → ℝ)) dom := by sorry
