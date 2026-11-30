-- Prove2me | Theorems.hex_e1.hex_72.Thm_GroundTheory_Automorphic_GL2Classical_IsWeightLevel_apply_realEmb_epsilon_mul
-- name    : GroundTheory.Automorphic.GL2Classical.IsWeightLevel.apply_realEmb_epsilon_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:55:24.596548+00:00
-- url     : https://prove2.me/theorems/e172e92e-205b-5e7b-992e-aee7ea09db5b
-- title:
--   Is Weight Level: apply real Emb epsilon mul
-- statement:
--   The Is Weight Level construction uses the apply real Emb epsilon mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ModerateGrowth.lean#L139-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/ModerateGrowth.lean#L139-L144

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

theorem GroundTheory.Automorphic.GL2Classical.IsWeightLevel.apply_realEmb_epsilon_mul {φ : AdelicGL ℚ 2 → ℂ} (hφ : IsWeightLevel N k φ)
    (y : GL (Fin 2) ℝ) : φ (realEmb (toReal epsilon * y)) = φ (realEmb y) := by sorry
