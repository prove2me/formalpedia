-- Prove2me | Theorems.hex_fb.hex_69.Thm_P2M_GroundTheory_Automorphic_GL2Classical__c_Jop_refl_799b955baf86
-- name    : P2M_GroundTheory_Automorphic_GL2Classical__c_Jop_refl_799b955baf86
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:15:18.735671+00:00
-- url     : https://prove2.me/theorems/fb69ffaf-132b-5ce0-a8c8-11de1410957d
-- title:
--   P2 M Ground Theory Automorphic GL2 Classical  c Jop refl 799b955baf86: P2 M Ground Theory Automorphic GL2 Classical  c Jop refl 799b955baf86
-- statement:
--   The P2 M Ground Theory Automorphic GL2 Classical  c Jop refl 799b955baf86 construction uses the P2 M Ground Theory Automorphic GL2 Classical  c Jop refl 799b955baf86 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/IrreducibleSpan.lean#L147-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2Classical/IrreducibleSpan.lean#L147-L150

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

theorem P2M_GroundTheory_Automorphic_GL2Classical__c_Jop_refl_799b955baf86 {x : archCompact ℚ 2} {w : ℂ} {hw : w ≠ 0} (hK : kMat x = toReal epsilon * kGL w hw)
    (ψ : cuspForms ℚ 2) : σc x (Jop ψ) = (-1 : ℂ) • Jop (σc x ψ) := by sorry

alias «GroundTheory».«Automorphic».«GL2Classical».«σc_Jop_refl» := P2M_GroundTheory_Automorphic_GL2Classical__c_Jop_refl_799b955baf86
