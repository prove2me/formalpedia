-- Prove2me | Theorems.hex_ee.hex_aa.Thm_GroundTheory_Automorphic_AutomorphicForm_mem_archHerm
-- name    : GroundTheory.Automorphic.AutomorphicForm.mem_archHerm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:57:14.12958+00:00
-- url     : https://prove2.me/theorems/eeaaa880-75a8-5dfd-9d22-ea5c7f11ba26
-- title:
--   Automorphic Form: mem arch Herm
-- statement:
--   The Automorphic Form construction uses the mem arch Herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableCartan.lean#L183-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableCartan.lean#L183-L184

import Mathlib
import Definitions.hex_23.hex_b4.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStructure
import Definitions.hex_0b.hex_03.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_CartanBasis
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableCartan
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra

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

theorem GroundTheory.Automorphic.AutomorphicForm.mem_archHerm {X : (isExpLieAlgebra K n).lieSubalgebra} :
    X ∈ archHerm K n ↔ (mat (X : ArchMatrix K n))ᴴ = mat (X : ArchMatrix K n) := by sorry
