-- Prove2me | Theorems.hex_eb.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_ChartEnergyCongruence_det_congr_5477887f6ffc
-- name    : P2M_GroundTheory_Heights__Heights_ChartEnergyCongruence_det_congr_5477887f6ffc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:33:08.310912+00:00
-- url     : https://prove2.me/theorems/eb3bd4a4-97bf-51de-8cc8-47944a441207
-- title:
--   P2 M Ground Theory Heights  Heights Chart Energy Congruence det congr 5477887f6ffc: P2 M Ground Theory Heights  Heights Chart Energy Congruence det congr 5477887f6ffc
-- statement:
--   The P2 M Ground Theory Heights  Heights Chart Energy Congruence det congr 5477887f6ffc construction uses the P2 M Ground Theory Heights  Heights Chart Energy Congruence det congr 5477887f6ffc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PChartEnergy.lean#L55-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PChartEnergy.lean#L55-L58

import Mathlib
import Definitions.hex_ff.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsChartEnergy
import Definitions.hex_cb.hex_48.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsChartEnergyInvariant
import Definitions.hex_6d.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsChartEnergyDiagonal
import Definitions.hex_9a.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PChartEnergy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo Matrix MeasureTheory
open scoped ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.ChartEnergyCongruence
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem P2M_GroundTheory_Heights__Heights_ChartEnergyCongruence_det_congr_5477887f6ffc (C X : Matrix n n ℂ) :
    (Cᴴ * X * C).det = (Complex.normSq C.det : ℂ) * X.det := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ChartEnergyCongruence».«det_congr» := P2M_GroundTheory_Heights__Heights_ChartEnergyCongruence_det_congr_5477887f6ffc
