-- Prove2me | Theorems.hex_f4.hex_0a.Thm_GroundTheory_Automorphic_AutomorphicForm_CuspidalAutomorphicRep_nonempty_adelicDecomposition
-- name    : GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRep.nonempty_adelicDecomposition
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T14:59:31.715606+00:00
-- url     : https://prove2.me/theorems/f40a7143-75fa-5ecd-9dc7-0ee2d6c0ec83
-- title:
--   Cuspidal Automorphic Rep: nonempty adelic Decomposition
-- statement:
--   The Cuspidal Automorphic Rep construction uses the nonempty adelic Decomposition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/NonemptyAdelicDecomposition.lean#L123-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/NonemptyAdelicDecomposition.lean#L123-L125

import Mathlib
import Definitions.hex_9f.hex_54.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_GKMain
import Definitions.hex_2f.hex_8e.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_GeneralLinearIntegers
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_ed.hex_bf.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_NonemptyAdelicDecomposition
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
open GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRep

theorem GroundTheory.Automorphic.AutomorphicForm.CuspidalAutomorphicRep.nonempty_adelicDecomposition (π : CuspidalAutomorphicRep K n)
    (hadm : π.toModule.IsAdmissible) : Nonempty (AdelicDecomposition π.toModule) := by sorry
