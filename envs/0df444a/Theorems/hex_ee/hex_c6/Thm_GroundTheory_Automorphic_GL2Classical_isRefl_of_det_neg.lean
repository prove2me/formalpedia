-- Prove2me | Theorems.hex_ee.hex_c6.Thm_GroundTheory_Automorphic_GL2Classical_isRefl_of_det_neg
-- name    : GroundTheory.Automorphic.GL2Classical.isRefl_of_det_neg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:14:25.600787+00:00
-- url     : https://prove2.me/theorems/eec66b45-2195-5fcb-b7a7-9d3aa46b28eb
-- title:
--   GL2 Classical: is Refl of det neg
-- statement:
--   The GL2 Classical construction uses the is Refl of det neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/IrreducibleSpan.lean#L70-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/IrreducibleSpan.lean#L70-L71

import Mathlib
import Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible
import Definitions.hex_8b.hex_3d.Def_GroundTheory_AutomorphicForms_GL2Classical_IrreducibleSpan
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
set_option linter.unusedSectionVars false

theorem GroundTheory.Automorphic.GL2Classical.isRefl_of_det_neg {x : archCompact ℚ 2} (h : (kMat x).det.val < 0) : IsRefl x := by sorry
