-- Prove2me | Theorems.hex_e9.hex_e7.Thm_GroundTheory_Automorphic_AutomorphicForm_finiteDimensional_archKSpan
-- name    : GroundTheory.Automorphic.AutomorphicForm.finiteDimensional_archKSpan
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T09:37:46.213451+00:00
-- url     : https://prove2.me/theorems/e9e7d51a-0cdc-5646-aed3-93744748e7d6
-- title:
--   Automorphic Form: finite Dimensional arch KSpan
-- statement:
--   The Automorphic Form construction uses the finite Dimensional arch KSpan property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableLaplacian.lean#L142-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableLaplacian.lean#L142-L162

import Mathlib
import Definitions.hex_23.hex_b4.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStructure
import Definitions.hex_1d.hex_0f.Def_GroundTheory_AutomorphicForms_GKModules_Casimir
import Definitions.hex_8e.hex_42.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DcAevalIntertwineAlt
import Definitions.hex_ba.hex_d0.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableLaplacian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
set_option linter.unusedSectionVars false
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Reduction
variable (φ : archSmooth K n)

theorem GroundTheory.Automorphic.AutomorphicForm.finiteDimensional_archKSpan (hK : IsKFinite (φ : AdelicGLn.AdelicGL K n → ℂ)) :
    FiniteDimensional ℂ (archKSpan φ) := by sorry
