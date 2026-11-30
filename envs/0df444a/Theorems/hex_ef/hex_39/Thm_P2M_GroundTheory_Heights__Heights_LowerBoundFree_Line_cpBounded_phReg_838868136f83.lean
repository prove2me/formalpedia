-- Prove2me | Theorems.hex_ef.hex_39.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_cpBounded_phReg_838868136f83
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_cpBounded_phReg_838868136f83
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:26:30.850708+00:00
-- url     : https://prove2.me/theorems/ef397b55-c791-5b16-8eb4-763d026d7f8b
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Line cp Bounded ph Reg 838868136f83: P2 M Ground Theory Heights  Heights Lower Bound Free Line cp Bounded ph Reg 838868136f83
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Line cp Bounded ph Reg 838868136f83 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Line cp Bounded ph Reg 838868136f83 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/FrameDefinitions/LineModel.lean#L145-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/FrameDefinitions/LineModel.lean#L145-L148

import Mathlib
import Definitions.hex_42.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_LineMu
import Definitions.hex_80.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_ProjectiveLine
import Definitions.hex_14.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PBoundedGlue
import Definitions.hex_08.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_LineModel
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.LowerBoundFree.Line
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Metric
open GroundTheory.Heights₂.Heights (CP)
open GroundTheory.Heights₂.Heights.Regular (RegChartData BoundedPshData)
open GroundTheory.Heights₂.Heights.Regular.ProjectiveLine
variable (II : IntersectionSystem)
  (hII : ∀ W : Ideal (MRing (PBlk 2)), IsArithVar W 1 → 0 ≤ II Unit (PBlk 2) W 1 ![fsLine 2])

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_cpBounded_phReg_838868136f83 (ρ : ReciprocityTheory.AnForm.A.Mollifier 1) (t : ℝ) (j : Fin cpBounded.N) (x : CP 1) :
    cpBounded.phReg ρ t j x = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«Line».«cpBounded_phReg» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_Line_cpBounded_phReg_838868136f83
