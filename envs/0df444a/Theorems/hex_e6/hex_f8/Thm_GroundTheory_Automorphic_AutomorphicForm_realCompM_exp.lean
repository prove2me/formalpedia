-- Prove2me | Theorems.hex_e6.hex_f8.Thm_GroundTheory_Automorphic_AutomorphicForm_realCompM_exp
-- name    : GroundTheory.Automorphic.AutomorphicForm.realCompM_exp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:57:13.884615+00:00
-- url     : https://prove2.me/theorems/e6f87635-9673-57b7-803c-0b464f87bdbc
-- title:
--   Automorphic Form: real Comp M exp
-- statement:
--   The Automorphic Form construction uses the real Comp M exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableCartan.lean#L381-L392
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/GKStableCartan.lean#L381-L392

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

theorem GroundTheory.Automorphic.AutomorphicForm.realCompM_exp (v : {w : InfinitePlace K // IsReal w}) (Y : ArchMatrix K n) :
    realCompM v (NormedSpace.exp Y) = NormedSpace.exp (realCompM v Y) := by sorry
