-- Prove2me | Theorems.hex_fd.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_lineRegT_tied_933c801a1816
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_lineRegT_tied_933c801a1816
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:32:41.529054+00:00
-- url     : https://prove2.me/theorems/fd6ec33e-4623-5f45-96f2-63c40819d4dd
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Line line Reg T tied 933c801a1816: P2 M Ground Theory Heights  Heights Lower Bound Free Line line Reg T tied 933c801a1816
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Line line Reg T tied 933c801a1816 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Line line Reg T tied 933c801a1816 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/FrameDefinitions/CpRegPhRegOfNonneg.lean#L122-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/FrameDefinitions/CpRegPhRegOfNonneg.lean#L122-L137

import Mathlib
import Definitions.hex_b9.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Weights
import Definitions.hex_08.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_LineModel
import Definitions.hex_7c.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_CpRegPhRegOfNonneg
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.Regular (RegChartData BoundedPshData)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
  {D : ComponentData II Ψ K ι Ω E}
open GroundTheory.Heights₂.Heights.LowerBoundFree.Line
open GroundTheory.Heights₂.Heights.Regular.ProjectiveLine
variable (II : IntersectionSystem)
  (hII : ∀ W : Ideal (MRing (PBlk 2)), IsArithVar W 1 → 0 ≤ II Unit (PBlk 2) W 1 ![fsLine 2])

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_lineRegT_tied_933c801a1816 : (lineRegT II hII).IsTied := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«Line».«lineRegT_tied» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_lineRegT_tied_933c801a1816
