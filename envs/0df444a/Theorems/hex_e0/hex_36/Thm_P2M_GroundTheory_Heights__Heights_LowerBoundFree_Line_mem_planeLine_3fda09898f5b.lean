-- Prove2me | Theorems.hex_e0.hex_36.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_mem_planeLine_3fda09898f5b
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_mem_planeLine_3fda09898f5b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:59:13.228195+00:00
-- url     : https://prove2.me/theorems/e0363269-8ec8-4f25-9ed7-37964cb8d8be
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Line mem plane Line 3fda09898f5b: P2 M Ground Theory Heights  Heights Lower Bound Free Line mem plane Line 3fda09898f5b
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Line mem plane Line 3fda09898f5b construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Line mem plane Line 3fda09898f5b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/CuspData.lean#L239-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/CuspData.lean#L239-L243

import Mathlib
import Definitions.hex_a8.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_EqZeroOfIsIsoSub
import Definitions.hex_c8.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CuspData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
open GroundTheory.Heights₂.Heights.LowerBoundFree.Line
open GaussianInt

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_mem_planeLine_3fda09898f5b {v : GaussianInt × GaussianInt} : v ∈ planeLine ↔ v.2 = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«Line».«mem_planeLine» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_mem_planeLine_3fda09898f5b
