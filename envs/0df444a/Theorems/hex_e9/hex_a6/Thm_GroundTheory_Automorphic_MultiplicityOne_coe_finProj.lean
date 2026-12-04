-- Prove2me | Theorems.hex_e9.hex_a6.Thm_GroundTheory_Automorphic_MultiplicityOne_coe_finProj
-- name    : GroundTheory.Automorphic.MultiplicityOne.coe_finProj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T13:45:58.958149+00:00
-- url     : https://prove2.me/theorems/e9a64cf2-ae9d-5d83-b2de-a81ef86623c7
-- title:
--   Multiplicity One: coe fin Proj
-- statement:
--   The Multiplicity One construction uses the coe fin Proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/FiniteLevelGroups.lean#L48-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/FiniteLevelGroups.lean#L48-L50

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

theorem GroundTheory.Automorphic.MultiplicityOne.coe_finProj (u : AdelicGLn.FiniteAdelicGL K n) :
    (finProj K n u : AdelicGLn.AdelicGL K n) =
      finEmb K n u * (centralSection K n (detModule K n (finEmb K n u)))⁻¹ := by sorry

attribute [defeq] GroundTheory.Automorphic.MultiplicityOne.coe_finProj
