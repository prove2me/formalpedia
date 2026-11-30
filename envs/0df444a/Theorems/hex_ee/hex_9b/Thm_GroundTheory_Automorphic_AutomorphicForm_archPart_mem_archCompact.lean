-- Prove2me | Theorems.hex_ee.hex_9b.Thm_GroundTheory_Automorphic_AutomorphicForm_archPart_mem_archCompact
-- name    : GroundTheory.Automorphic.AutomorphicForm.archPart_mem_archCompact
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:39:42.640522+00:00
-- url     : https://prove2.me/theorems/ee9bb504-c2b4-5d2a-a314-02fea9d31275
-- title:
--   Automorphic Form: arch Part mem arch Compact
-- statement:
--   The Automorphic Form construction uses the arch Part mem arch Compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Translation.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Translation.lean#L50-L52

import Mathlib
import Definitions.hex_2d.hex_c1.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ConstantTerm
import Definitions.hex_12.hex_f2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Translation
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
open Reduction

theorem GroundTheory.Automorphic.AutomorphicForm.archPart_mem_archCompact {k : AdelicGLn.AdelicGL K n} (hk : k ∈ maxCompact) :
    archPart k ∈ archCompact K n := by sorry
