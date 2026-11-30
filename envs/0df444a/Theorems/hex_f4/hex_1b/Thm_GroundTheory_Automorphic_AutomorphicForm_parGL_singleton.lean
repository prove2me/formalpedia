-- Prove2me | Theorems.hex_f4.hex_1b.Thm_GroundTheory_Automorphic_AutomorphicForm_parGL_singleton
-- name    : GroundTheory.Automorphic.AutomorphicForm.parGL_singleton
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:26:05.006134+00:00
-- url     : https://prove2.me/theorems/f41b4e6d-c81c-5f15-8f7f-8c9820fe162c
-- title:
--   Automorphic Form: par GL singleton
-- statement:
--   The Automorphic Form construction uses the par GL singleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableParabolic.lean#L169-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableParabolic.lean#L169-L185

import Mathlib
import Definitions.hex_2d.hex_c1.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ConstantTerm
import Definitions.hex_2f.hex_14.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableParabolic
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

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
open GroundTheory.Automorphic.AutomorphicForm
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {S : Finset ℕ}

theorem GroundTheory.Automorphic.AutomorphicForm.parGL_singleton {R : Type*} [CommRing R] {r : ℕ} (X : UPos n r → R) :
    parGL (fun q => X ((pposSingletonEquiv n r).symm q)) = unipGL X := by sorry
