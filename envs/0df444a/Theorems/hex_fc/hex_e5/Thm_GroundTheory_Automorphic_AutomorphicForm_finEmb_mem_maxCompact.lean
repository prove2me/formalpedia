-- Prove2me | Theorems.hex_fc.hex_e5.Thm_GroundTheory_Automorphic_AutomorphicForm_finEmb_mem_maxCompact
-- name    : GroundTheory.Automorphic.AutomorphicForm.finEmb_mem_maxCompact
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:19:13.194902+00:00
-- url     : https://prove2.me/theorems/fce54d2d-f315-5233-b325-d0d68329bcc3
-- title:
--   Automorphic Form: fin Emb mem max Compact
-- statement:
--   The Automorphic Form construction uses the fin Emb mem max Compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Uniform.lean#L65-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AutomorphicFormSpaces/Uniform.lean#L65-L79

import Mathlib
import Definitions.hex_aa.hex_79.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_HasModerateGrowthZero
import Definitions.hex_6f.hex_79.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_Uniform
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
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
open Reduction

theorem GroundTheory.Automorphic.AutomorphicForm.finEmb_mem_maxCompact {y : AdelicGLn.FiniteAdelicGL K n}
    (hy : y ∈ AdelicGLn.integralFiniteGL K n) : finEmb K n y ∈ maxCompact := by sorry
