-- Prove2me | Theorems.hex_e5.hex_34.Thm_PositivityTheory_Pf1_LocalLanglands_KernelCondition_G7_isShellReps
-- name    : PositivityTheory.Pf1.LocalLanglands.KernelCondition.G7.isShellReps
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:50:52.474637+00:00
-- url     : https://prove2.me/theorems/e534ae91-f27c-5ede-9dc5-10fbbb67175c
-- title:
--   G7: is Shell Reps
-- statement:
--   The G7 construction uses the is Shell Reps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalLanglandsExistence/ContinuousOfIsSmoothChar.lean#L135-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalLanglandsExistence/ContinuousOfIsSmoothChar.lean#L135-L153

import Definitions.hex_b4.hex_62.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DeligneLocalConstants_6164282d955fb84b
import Definitions.hex_02.hex_94.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PowFamIsDeligneMeas_ee55ad628f123fc7
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_b5.hex_6e.Def_GroundTheory_LocalFields_LocalZetaEpsilon
import Definitions.hex_47.hex_0e.Def_GroundTheory_LocalFields_LocalZetaGauss
import Definitions.hex_6f.hex_46.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_ContinuousOfIsSmoothChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.LocalLanglands PositivityTheory.Pf1.LocalLanglands.KernelCondition PositivityTheory.Pf1.LocalLanglands.KernelCondition.G7
open ValuativeRel GroundTheory.LocalField
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open Classical

theorem PositivityTheory.Pf1.LocalLanglands.KernelCondition.G7.isShellReps {n : ℤ} {a : ℕ} (ha : 1 ≤ a) :
    GlobalTheory.LocLanglands.IsShellReps (unifUnit k ^ n) a
      (Finset.univ.image (shellPt (k := k) (n - a) (a := a))) := by sorry
