-- Prove2me | Theorems.hex_fa.hex_94.Thm_GroundTheory_Automorphic_AutomorphicForm_extensionEmbeddingOfIsReal_symm
-- name    : GroundTheory.Automorphic.AutomorphicForm.extensionEmbeddingOfIsReal_symm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:57:13.953021+00:00
-- url     : https://prove2.me/theorems/fa947ee1-44d0-5758-b39e-f63350d66399
-- title:
--   Automorphic Form: extension Embedding Of Is Real symm
-- statement:
--   The Automorphic Form construction uses the extension Embedding Of Is Real symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableCartan.lean#L431-L437
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableCartan.lean#L431-L437

import Mathlib
import Definitions.hex_23.hex_b4.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStructure
import Definitions.hex_0b.hex_03.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_CartanBasis
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableCartan
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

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

theorem GroundTheory.Automorphic.AutomorphicForm.extensionEmbeddingOfIsReal_symm (z : mixedSpace K) {w : InfinitePlace K} (hw : IsReal w) :
    InfinitePlace.Completion.extensionEmbeddingOfIsReal hw
      ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm z w) = z.1 ⟨w, hw⟩ := by sorry
