-- Prove2me | Theorems.hex_f9.hex_26.Thm_GroundTheory_Automorphic_GL2Classical_one_le_const_mul_height_mul_vecHeight
-- name    : GroundTheory.Automorphic.GL2Classical.one_le_const_mul_height_mul_vecHeight
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:53:13.000701+00:00
-- url     : https://prove2.me/theorems/f92690a3-de6b-4ecc-8ab3-8ef8e1f65a21
-- title:
--   GL2 Classical: one le const mul height mul vec Height
-- statement:
--   The GL2 Classical construction uses the one le const mul height mul vec Height property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/GrowthReduction.lean#L28-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/GrowthReduction.lean#L28-L62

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

theorem GroundTheory.Automorphic.GL2Classical.one_le_const_mul_height_mul_vecHeight (g : AdelicGLn.AdelicGL K n) {x : Fin n → K}
    (hx : x ≠ 0) :
    1 ≤ (∏ w : InfinitePlace K, (√(n : ℝ) * n) ^ w.mult) * AutomorphicForm.height g *
      Reduction.height g x := by sorry
