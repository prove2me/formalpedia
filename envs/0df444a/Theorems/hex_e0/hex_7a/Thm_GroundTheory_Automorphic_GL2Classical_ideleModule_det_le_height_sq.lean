-- Prove2me | Theorems.hex_e0.hex_7a.Thm_GroundTheory_Automorphic_GL2Classical_ideleModule_det_le_height_sq
-- name    : GroundTheory.Automorphic.GL2Classical.ideleModule_det_le_height_sq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:49:53.659702+00:00
-- url     : https://prove2.me/theorems/e07a5c6f-110b-53b7-8fc7-e9bc981375d0
-- title:
--   GL2 Classical: idele Module det le height sq
-- statement:
--   The GL2 Classical construction uses the idele Module det le height sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/GrowthReduction.lean#L104-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/GrowthReduction.lean#L104-L137

import Mathlib
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
import Definitions.hex_ee.hex_a2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Height
import Definitions.hex_f5.hex_e4.Def_GroundTheory_AutomorphicForms_GL2Classical_Cuspidal
import Definitions.hex_0d.hex_68.Def_GroundTheory_AutomorphicForms_GL2Classical_KFinite
import Definitions.hex_ef.hex_41.Def_GroundTheory_AutomorphicForms_GL2Classical_GrowthReduction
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
open AdelicGLn AutomorphicForm Reduction GroundTheory.Global GroundTheory.Global.IdeleGroup
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.GL2Classical.ideleModule_det_le_height_sq (g : AdelicGLn.AdelicGL K 2) :
    (ideleModule K (AdelicGLn.det K 2 g) : ℝ) ≤
      (∏ w : InfinitePlace K, (2 : ℝ) ^ w.mult) * AutomorphicForm.height g ^ 2 := by sorry
