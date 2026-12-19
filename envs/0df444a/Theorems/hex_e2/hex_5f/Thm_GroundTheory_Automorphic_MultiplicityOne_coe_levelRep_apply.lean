-- Prove2me | Theorems.hex_e2.hex_5f.Thm_GroundTheory_Automorphic_MultiplicityOne_coe_levelRep_apply
-- name    : GroundTheory.Automorphic.MultiplicityOne.coe_levelRep_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T01:20:14.204768+00:00
-- url     : https://prove2.me/theorems/e25f6d56-d020-541b-88fd-b89e2cfe32f0
-- title:
--   Multiplicity One: coe level Rep apply
-- statement:
--   The Multiplicity One construction uses the coe level Rep apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/FiniteFactor.lean#L133-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/FiniteFactor.lean#L133-L134

import Mathlib
import Definitions.hex_0c.hex_28.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteLevel
import Definitions.hex_36.hex_75.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteLevelGroups
import Definitions.hex_ab.hex_ae.Def_GroundTheory_AutomorphicForms_MultiplicityOne_OpenSubgroupRep
import Definitions.hex_c7.hex_3f.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteFactor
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
set_option linter.unusedSectionVars false
open Reduction AutomorphicForm RightCosetSpace CuspidalSpectrum
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (σ : UnitaryRep (normOneGL K n) H) (U : Subgroup (AdelicGLn.FiniteAdelicGL K n))

theorem GroundTheory.Automorphic.MultiplicityOne.coe_levelRep_apply (x : levelSubgroup K n U) (v : fixedSubspace σ U) :
    ((levelRep σ U x v : fixedSubspace σ U) : H) = σ x v := by sorry

attribute [defeq] GroundTheory.Automorphic.MultiplicityOne.coe_levelRep_apply
