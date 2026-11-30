-- Prove2me | Theorems.hex_e8.hex_41.Thm_GroundTheory_Automorphic_AutomorphicForm_archSlice_uAction
-- name    : GroundTheory.Automorphic.AutomorphicForm.archSlice_uAction
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:31:36.470911+00:00
-- url     : https://prove2.me/theorems/e841dcd7-4833-50c9-aae7-43070dfb1660
-- title:
--   Automorphic Form: arch Slice u Action
-- statement:
--   The Automorphic Form construction uses the arch Slice u Action property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/ArchSliceUAction.lean#L108-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/ArchSliceUAction.lean#L108-L111

import Mathlib
import Definitions.hex_3c.hex_cc.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Archimedean
import Definitions.hex_cc.hex_16.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_LeftTranslate
import Definitions.hex_ee.hex_a2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Height
import Definitions.hex_a0.hex_43.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ArchSliceUAction
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra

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
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.AutomorphicForm.archSlice_uAction (u : UEnv K n) (φ : archSmooth K n) (g : AdelicGLn.AdelicGL K n) :
    archSlice (uAction u φ : AdelicGLn.AdelicGL K n → ℂ) g =
      ((isExpLieAlgebra K n).rightUAction u (sliceL g φ) : archGroup K n → ℂ) := by sorry
