-- Prove2me | Theorems.hex_ee.hex_b7.Thm_GroundTheory_Automorphic_AutomorphicForm_complexCompM_exp
-- name    : GroundTheory.Automorphic.AutomorphicForm.complexCompM_exp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:57:14.119353+00:00
-- url     : https://prove2.me/theorems/eeb79ad3-347f-5e19-8a0f-73a5029159a5
-- title:
--   Automorphic Form: complex Comp M exp
-- statement:
--   The Automorphic Form construction uses the complex Comp M exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableCartan.lean#L394-L405
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableCartan.lean#L394-L405

import Mathlib
import Definitions.hex_23.hex_b4.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStructure
import Definitions.hex_0b.hex_03.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_CartanBasis
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableCartan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.AutomorphicForm
set_option linter.unusedSectionVars false
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open scoped Classical

theorem GroundTheory.Automorphic.AutomorphicForm.complexCompM_exp (v : {w : InfinitePlace K // IsComplex w}) (Y : ArchMatrix K n) :
    complexCompM v (NormedSpace.exp Y) = NormedSpace.exp (complexCompM v Y) := by sorry
