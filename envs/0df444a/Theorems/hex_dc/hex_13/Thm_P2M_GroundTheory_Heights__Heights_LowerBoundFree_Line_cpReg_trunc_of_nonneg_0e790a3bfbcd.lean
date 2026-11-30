-- Prove2me | Theorems.hex_dc.hex_13.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_cpReg_trunc_of_nonneg_0e790a3bfbcd
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_cpReg_trunc_of_nonneg_0e790a3bfbcd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:32:42.350198+00:00
-- url     : https://prove2.me/theorems/dc136779-a1d2-58f6-b863-b5820aa1fb16
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Line cp Reg trunc of nonneg 0e790a3bfbcd: P2 M Ground Theory Heights  Heights Lower Bound Free Line cp Reg trunc of nonneg 0e790a3bfbcd
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Line cp Reg trunc of nonneg 0e790a3bfbcd construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Line cp Reg trunc of nonneg 0e790a3bfbcd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/FrameDefinitions/CpRegPhRegOfNonneg.lean#L101-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/FrameDefinitions/CpRegPhRegOfNonneg.lean#L101-L111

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_cpReg_trunc_of_nonneg_0e790a3bfbcd {K : ℝ} (hK : 0 ≤ K) (j : Fin cpReg.N) : cpReg.trunc K j = fun _ => 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«Line».«cpReg_trunc_of_nonneg» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_cpReg_trunc_of_nonneg_0e790a3bfbcd
