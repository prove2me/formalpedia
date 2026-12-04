-- Prove2me | Theorems.hex_e4.hex_29.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleAF___finRep_57d641bcdb4f
-- name    : P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleAF___finRep_57d641bcdb4f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:52:15.405998+00:00
-- url     : https://prove2.me/theorems/e4292832-3fca-5d8d-8869-9d16690b1ab3
-- title:
--   P2 M Ground Theory Automorphic Automorphic Form gk Module AF   fin Rep 57d641bcdb4f: P2 M Ground Theory Automorphic Automorphic Form gk Module AF   fin Rep 57d641bcdb4f
-- statement:
--   The P2 M Ground Theory Automorphic Automorphic Form gk Module AF   fin Rep 57d641bcdb4f construction uses the P2 M Ground Theory Automorphic Automorphic Form gk Module AF   fin Rep 57d641bcdb4f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStable.lean#L424-L427
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStable.lean#L424-L427

import Mathlib
import Definitions.hex_34.hex_fd.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableConv
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableCartan
import Definitions.hex_ba.hex_d0.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableLaplacian
import Definitions.hex_2f.hex_14.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableParabolic
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
attribute [local instance 100] LieRing.ofAssociativeRing
open GroundTheory.Automorphic.AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Reduction

theorem P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleAF___finRep_57d641bcdb4f (k : archCompact K n) (h : AdelicGLn.FiniteAdelicGL K n)
    (φ : automorphicForms K n) :
    (gkModuleAF K n).σ k (finRep K n h φ) = finRep K n h ((gkModuleAF K n).σ k φ) := by sorry

alias «GroundTheory».«Automorphic».«AutomorphicForm».«gkModuleAF_σ_finRep» := P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleAF___finRep_57d641bcdb4f
