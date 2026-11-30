-- Prove2me | Theorems.hex_eb.hex_75.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_integralCore_le_6b2bf803b464
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_integralCore_le_6b2bf803b464
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:32:33.226415+00:00
-- url     : https://prove2.me/theorems/eb75e3b5-c722-5fb5-ab02-56b62e0922cb
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume integral Core le 6b2bf803b464: P2 M Ground Theory Heights  Heights Finite Covolume integral Core le 6b2bf803b464
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume integral Core le 6b2bf803b464 construction uses the P2 M Ground Theory Heights  Heights Finite Covolume integral Core le 6b2bf803b464 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/CoreLatticeEqOfMemCoreStabilizer.lean#L55-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/CoreLatticeEqOfMemCoreStabilizer.lean#L55-L58

import Mathlib
import Definitions.hex_bc.hex_da.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_AdelicLattice
import Definitions.hex_80.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_CoreLatticeEqOfMemCoreStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume
open Module Matrix TensorProduct Topology NumberField IsDedekindDomain GroundTheory.Automorphic
  GroundTheory.Global
attribute [local instance] tensorTopology finite_of_isQuadraticExtension isModuleTopology_tensor
  isTopologicalRing_tensor
variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [Field E] [NumberField E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] (b : Basis κ K E)

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_integralCore_le_6b2bf803b464 : integralCore ι b ≤ stdSub ι b := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«integralCore_le» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_integralCore_le_6b2bf803b464
