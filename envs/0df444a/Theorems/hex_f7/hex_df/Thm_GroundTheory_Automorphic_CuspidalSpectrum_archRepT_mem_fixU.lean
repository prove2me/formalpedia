-- Prove2me | Theorems.hex_f7.hex_df.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archRepT_mem_fixU
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.archRepT_mem_fixU
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T00:38:37.492806+00:00
-- url     : https://prove2.me/theorems/f7df8b76-66f3-5ef2-b7dc-247b8fdfb087
-- title:
--   Cuspidal Spectrum: arch Rep T mem fix U
-- statement:
--   The Cuspidal Spectrum construction uses the arch Rep T mem fix U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/NonEmptyOps.lean#L164-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/NonEmptyOps.lean#L164-L167

import Mathlib
import Definitions.hex_37.hex_89.Def_GroundTheory_AutomorphicForms_L2LocalComponents_Summand
import Definitions.hex_54.hex_3f.Def_GroundTheory_AutomorphicForms_L2LocalComponents_CenterCommute
import Definitions.hex_28.hex_15.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchBump
import Definitions.hex_47.hex_48.Def_GroundTheory_AutomorphicForms_L2LocalComponents_NonEmptyOps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm Reduction
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
variable (ν : Measure (archGroup K n)) [ν.IsHaarMeasure]

theorem GroundTheory.Automorphic.CuspidalSpectrum.archRepT_mem_fixU {U : Subgroup (AdelicGLn.integralFiniteGL K n)} (a : archGroup K n)
    {y : CuspL2 μ} (hy : y ∈ fixU μ U) : archRepT μ a y ∈ fixU μ U := by sorry
