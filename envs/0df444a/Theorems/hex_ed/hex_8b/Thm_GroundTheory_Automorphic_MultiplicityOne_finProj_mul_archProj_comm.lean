-- Prove2me | Theorems.hex_ed.hex_8b.Thm_GroundTheory_Automorphic_MultiplicityOne_finProj_mul_archProj_comm
-- name    : GroundTheory.Automorphic.MultiplicityOne.finProj_mul_archProj_comm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T14:58:35.19015+00:00
-- url     : https://prove2.me/theorems/ed8b12be-565d-5214-9e50-12b833992009
-- title:
--   Multiplicity One: fin Proj mul arch Proj comm
-- statement:
--   The Multiplicity One construction uses the fin Proj mul arch Proj comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/FiniteLevelGroups.lean#L68-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/FiniteLevelGroups.lean#L68-L74

import Mathlib
import Definitions.hex_67.hex_1e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Smoothing
import Definitions.hex_36.hex_75.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteLevelGroups
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.MultiplicityOne
open Reduction AutomorphicForm CuspidalSpectrum
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.MultiplicityOne.finProj_mul_archProj_comm (u : AdelicGLn.FiniteAdelicGL K n) (A : ArchUnits K n) :
    finProj K n u * archProj K n A = archProj K n A * finProj K n u := by sorry
