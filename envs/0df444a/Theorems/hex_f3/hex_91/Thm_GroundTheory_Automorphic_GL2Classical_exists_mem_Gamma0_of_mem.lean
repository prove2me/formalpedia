-- Prove2me | Theorems.hex_f3.hex_91.Thm_GroundTheory_Automorphic_GL2Classical_exists_mem_Gamma0_of_mem
-- name    : GroundTheory.Automorphic.GL2Classical.exists_mem_Gamma0_of_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:02:14.796115+00:00
-- url     : https://prove2.me/theorems/f391cf72-8e7f-53d0-8ba3-23d5aa8fb4b8
-- title:
--   GL2 Classical: exists mem Gamma0 of mem
-- statement:
--   The GL2 Classical construction uses the exists mem Gamma0 of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Adelic.lean#L128-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Adelic.lean#L128-L146

import Mathlib
import Definitions.hex_43.hex_5c.Def_GroundTheory_AutomorphicForms_GL2Classical_ExistsIntOfMemIntegralFiniteAdeles
import Definitions.hex_3c.hex_cc.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Archimedean
import Definitions.hex_1b.hex_13.Def_GroundTheory_AutomorphicForms_GL2Classical_Adelic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix CongruenceSubgroup
open GroundTheory.Global
open scoped MatrixGroups
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable (N : ℕ) [NeZero N]

theorem GroundTheory.Automorphic.GL2Classical.exists_mem_Gamma0_of_mem {γ : GL (Fin 2) ℚ} (hγ : finiteDiagonal ℚ 2 γ ∈ Gamma0Level N)
    (hdet : 0 < (γ.det.val : ℚ)) :
    ∃ σ ∈ Gamma0 N, Matrix.SpecialLinearGroup.mapGL ℚ σ = γ := by sorry
