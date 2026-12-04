-- Prove2me | Theorems.hex_fd.hex_0e.Thm_GroundTheory_Automorphic_AutomorphicForm_AdelicDecomposition_nonempty_equiv_arch
-- name    : GroundTheory.Automorphic.AutomorphicForm.AdelicDecomposition.nonempty_equiv_arch
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:50:23.333216+00:00
-- url     : https://prove2.me/theorems/fd0e9a58-6aeb-5475-9bea-6d6563c314cf
-- title:
--   Adelic Decomposition: nonempty equiv arch
-- statement:
--   The Adelic Decomposition construction uses the nonempty equiv arch property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/NonemptyAdelicDecomposition.lean#L81-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/NonemptyAdelicDecomposition.lean#L81-L83

import Mathlib
import Definitions.hex_9f.hex_54.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_GKMain
import Definitions.hex_2f.hex_8e.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_GeneralLinearIntegers
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_ed.hex_bf.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_NonemptyAdelicDecomposition
import Theorems.hex_58.hex_24.Thm_GroundTheory_Automorphic_GKTensor_GKLModule_Decomposition_nonempty_equiv_arch

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
universe u
open GroundTheory GroundTheory.Automorphic
attribute [local instance 100] LieRing.ofAssociativeRing
open Set Module Filter IsDedekindDomain NumberField GKTensor RestrictedTensor
open GroundTheory.Automorphic.AutomorphicForm
variable (K : Type*) [Field K] [NumberField K] (n : ℕ)
variable {K n}
open GroundTheory.Automorphic.AutomorphicForm.AdelicDecomposition
variable {V : Type u} [AddCommGroup V] [Module ℂ V] {Mx : AdelicGKModule K n V}

theorem GroundTheory.Automorphic.AutomorphicForm.AdelicDecomposition.nonempty_equiv_arch (D D' : AdelicDecomposition Mx) :
    Nonempty (D.toDecomposition.π₁.rep.Equiv D'.toDecomposition.π₁.rep) := by sorry
