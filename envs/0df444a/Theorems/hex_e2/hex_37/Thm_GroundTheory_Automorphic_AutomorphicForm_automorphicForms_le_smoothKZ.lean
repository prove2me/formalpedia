-- Prove2me | Theorems.hex_e2.hex_37.Thm_GroundTheory_Automorphic_AutomorphicForm_automorphicForms_le_smoothKZ
-- name    : GroundTheory.Automorphic.AutomorphicForm.automorphicForms_le_smoothKZ
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:30:02.395495+00:00
-- url     : https://prove2.me/theorems/e2371467-fd19-5c9a-bc72-35175725621c
-- title:
--   Automorphic Form: automorphic Forms le smooth KZ
-- statement:
--   The Automorphic Form construction uses the automorphic Forms le smooth KZ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/SmoothKZ.lean#L95-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/SmoothKZ.lean#L95-L96

import Mathlib
import Definitions.hex_12.hex_f2.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Translation
import Definitions.hex_70.hex_c3.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_SmoothKZ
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
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Reduction

theorem GroundTheory.Automorphic.AutomorphicForm.automorphicForms_le_smoothKZ : automorphicForms K n ≤ smoothKZ K n := by sorry
