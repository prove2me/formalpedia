-- Prove2me | Theorems.hex_f2.hex_a4.Thm_GroundTheory_Automorphic_GL2Classical_exists_borelGL_mul_kGL_mul_epsilon
-- name    : GroundTheory.Automorphic.GL2Classical.exists_borelGL_mul_kGL_mul_epsilon
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:55:24.200722+00:00
-- url     : https://prove2.me/theorems/f2a4effd-be62-5180-8fb6-b393a3158c25
-- title:
--   GL2 Classical: exists borel GL mul k GL mul epsilon
-- statement:
--   The GL2 Classical construction uses the exists borel GL mul k GL mul epsilon property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ModerateGrowth.lean#L199-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ModerateGrowth.lean#L199-L212

import Mathlib
import Definitions.hex_ef.hex_41.Def_GroundTheory_AutomorphicForms_GL2Classical_GrowthReduction
import Definitions.hex_0d.hex_68.Def_GroundTheory_AutomorphicForms_GL2Classical_KFinite
import Definitions.hex_2f.hex_56.Def_GroundTheory_AutomorphicForms_GL2Classical_ModerateGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Set Filter Topology CongruenceSubgroup
open UpperHalfPlane hiding I I_re I_im
open scoped NumberField.AdeleRing MatrixGroups ModularForm Manifold
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm GroundTheory.Global ModularForm
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable {N : ℕ} [NeZero N] {k : ℤ}

theorem GroundTheory.Automorphic.GL2Classical.exists_borelGL_mul_kGL_mul_epsilon (z : ℍ) (r : ℝ) (hr : (r : ℂ) ≠ 0) :
    ∃ z' : ℍ, z'.im = z.im ∧
      borelGL z * kGL (r : ℂ) hr * toReal epsilon = toReal epsilon * borelGL z' * kGL (r : ℂ) hr := by sorry
