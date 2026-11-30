-- Prove2me | Theorems.hex_e0.hex_bf.Thm_GroundTheory_Automorphic_AutomorphicForm_continuous_parGL
-- name    : GroundTheory.Automorphic.AutomorphicForm.continuous_parGL
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:26:12.573067+00:00
-- url     : https://prove2.me/theorems/e0bff239-7d22-52a4-8159-5131c9b64383
-- title:
--   Automorphic Form: continuous par GL
-- statement:
--   The Automorphic Form construction uses the continuous par GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableParabolic.lean#L78-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableParabolic.lean#L78-L85

import Mathlib
import Definitions.hex_2d.hex_c1.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ConstantTerm
import Definitions.hex_2f.hex_14.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableParabolic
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

theorem GroundTheory.Automorphic.AutomorphicForm.continuous_parGL :
    Continuous (parGL : (PPos n S → 𝔸[K]) → AdelicGLn.AdelicGL K n) := by sorry
