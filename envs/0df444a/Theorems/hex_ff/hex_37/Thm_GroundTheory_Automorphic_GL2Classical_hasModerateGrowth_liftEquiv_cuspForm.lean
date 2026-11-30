-- Prove2me | Theorems.hex_ff.hex_37.Thm_GroundTheory_Automorphic_GL2Classical_hasModerateGrowth_liftEquiv_cuspForm
-- name    : GroundTheory.Automorphic.GL2Classical.hasModerateGrowth_liftEquiv_cuspForm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:33:17.563341+00:00
-- url     : https://prove2.me/theorems/ff37541a-e3ca-4a14-ac6b-8f519da149ba
-- title:
--   GL2 Classical: has Moderate Growth lift Equiv cusp Form
-- statement:
--   The GL2 Classical construction uses the has Moderate Growth lift Equiv cusp Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Growth.lean#L50-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Growth.lean#L50-L54

import Mathlib
import Definitions.hex_65.hex_a7.Def_GroundTheory_AutomorphicForms_GL2Classical_IsWeightLevelAdelicLift
import Definitions.hex_c5.hex_e1.Def_GroundTheory_AutomorphicForms_GL2Classical_Growth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup UpperHalfPlane ModularForm Filter Topology
open scoped MatrixGroups ModularForm
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
variable {N : ℕ} [NeZero N] {k : ℤ}

theorem GroundTheory.Automorphic.GL2Classical.hasModerateGrowth_liftEquiv_cuspForm
    (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k) :
    HasModerateGrowth (liftEquiv N k f.toSlashInvariantForm : AdelicGL ℚ 2 → ℂ) := by sorry
