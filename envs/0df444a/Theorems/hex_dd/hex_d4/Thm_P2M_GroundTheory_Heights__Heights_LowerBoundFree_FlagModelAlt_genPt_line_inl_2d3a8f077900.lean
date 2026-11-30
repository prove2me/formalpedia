-- Prove2me | Theorems.hex_dd.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagModelAlt_genPt_line_inl_2d3a8f077900
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagModelAlt_genPt_line_inl_2d3a8f077900
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:22:20.051617+00:00
-- url     : https://prove2.me/theorems/ddd48391-b746-4740-81a8-3c002a05e754
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Model Alt gen Pt line inl 2d3a8f077900: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Model Alt gen Pt line inl 2d3a8f077900
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Model Alt gen Pt line inl 2d3a8f077900 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Model Alt gen Pt line inl 2d3a8f077900 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ValPolyLineX.lean#L67-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/ValPolyLineX.lean#L67-L69

import Mathlib
import Definitions.hex_38.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_VarMapInjective
import Definitions.hex_ec.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Values
import Definitions.hex_64.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ValPolyLineX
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagModelAlt
open Line

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagModelAlt_genPt_line_inl_2d3a8f077900 :
    genPt linePlData linePlData.e ⟨Sum.inl (), (0 : Fin 2)⟩ =
      X (Sum.inl (Sum.inl ())) * C (lineDataHodgeZero.y ⟨(), 0⟩) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagModelAlt».«genPt_line_inl» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagModelAlt_genPt_line_inl_2d3a8f077900
