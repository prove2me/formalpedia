-- Prove2me | Theorems.hex_e1.hex_0c.Thm_GroundTheory_Automorphic_GL2Classical_weight_pos_of_coeff_one
-- name    : GroundTheory.Automorphic.GL2Classical.weight_pos_of_coeff_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:21:47.34053+00:00
-- url     : https://prove2.me/theorems/e10cb966-e34d-51c7-898b-518d13b32024
-- title:
--   GL2 Classical: weight pos of coeff one
-- statement:
--   The GL2 Classical construction uses the weight pos of coeff one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Irreducible.lean#L20-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/Irreducible.lean#L20-L37

import Mathlib
import Definitions.hex_8b.hex_3d.Def_GroundTheory_AutomorphicForms_GL2Classical_IrreducibleSpan
import Definitions.hex_71.hex_c2.Def_GroundTheory_AutomorphicForms_GL2Classical_Irreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup ModularForm Complex
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
local notation "𝕢₁" => Function.Periodic.qParam 1
variable {N : ℕ} [NeZero N] {k : ℤ}

theorem GroundTheory.Automorphic.GL2Classical.weight_pos_of_coeff_one (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k)
    (hf1 : (qExpansion 1 f).coeff 1 = 1) : 0 < k := by sorry
