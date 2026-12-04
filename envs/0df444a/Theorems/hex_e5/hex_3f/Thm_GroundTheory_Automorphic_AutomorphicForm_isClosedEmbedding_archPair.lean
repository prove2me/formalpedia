-- Prove2me | Theorems.hex_e5.hex_3f.Thm_GroundTheory_Automorphic_AutomorphicForm_isClosedEmbedding_archPair
-- name    : GroundTheory.Automorphic.AutomorphicForm.isClosedEmbedding_archPair
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:38:01.601396+00:00
-- url     : https://prove2.me/theorems/e53fb587-a019-5697-a895-ba8c73d6ff0f
-- title:
--   Automorphic Form: is Closed Embedding arch Pair
-- statement:
--   The Automorphic Form construction uses the is Closed Embedding arch Pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/ArchBump.lean#L377-L384
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/ArchBump.lean#L377-L384

import Mathlib
import Definitions.hex_f2.hex_27.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchPolar
import Definitions.hex_90.hex_b3.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchHaar
import Definitions.hex_0b.hex_03.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_CartanBasis
import Definitions.hex_28.hex_15.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchBump
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix MeasureTheory Topology Filter
open scoped NumberField.AdeleRing ContDiff Manifold
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.AutomorphicForm
open scoped Classical
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.AutomorphicForm.isClosedEmbedding_archPair :
    Topology.IsClosedEmbedding (fun a : archGroup K n =>
      Units.embedProduct (ArchMatrix K n) (a : (ArchMatrix K n)ˣ)) := by sorry
