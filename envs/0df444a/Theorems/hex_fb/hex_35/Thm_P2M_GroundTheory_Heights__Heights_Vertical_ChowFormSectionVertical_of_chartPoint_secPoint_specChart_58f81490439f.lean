-- Prove2me | Theorems.hex_fb.hex_35.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChowFormSectionVertical_of_chartPoint_secPoint_specChart_58f81490439f
-- name    : P2M_GroundTheory_Heights__Heights_Vertical_ChowFormSectionVertical_of_chartPoint_secPoint_specChart_58f81490439f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T10:16:53.336062+00:00
-- url     : https://prove2.me/theorems/fb356d79-59e1-5240-8e2e-d3f7bc22c431
-- title:
--   P2 M Ground Theory Heights  Heights Vertical Chow Form Section Vertical of chart Point sec Point spec Chart 58f81490439f: P2 M Ground Theory Heights  Heights Vertical Chow Form Section Vertical of cha
-- statement:
--   The P2 M Ground Theory Heights  Heights Vertical Chow Form Section Vertical of chart Point sec Point spec Chart 58f81490439f construction uses the P2 M Ground Theory Heights  Heights Vertical Chow Form Section Vertical of chart Point sec Point spec Chart 58f81490439f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/VerticalDivisors/OfChartPointSecPointSpecChart.lean#L36-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/VerticalDivisors/OfChartPointSecPointSpecChart.lean#L36-L41

import Mathlib
import Definitions.hex_40.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_Assembly
import Definitions.hex_57.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_PGenSecSeparable
import Definitions.hex_c4.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_PFibreClosedComponent
import Definitions.hex_6e.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_PGenSecKer
import Definitions.hex_38.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_PFiniteOrd
import Definitions.hex_04.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_OfChartPointSecPointSpecChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Vertical
open MvPolynomial NumberField IsDedekindDomain

theorem P2M_GroundTheory_Heights__Heights_Vertical_ChowFormSectionVertical_of_chartPoint_secPoint_specChart_58f81490439f
    (hTrdeg : ChartPointTrdeg.Statement) (hSep : SecPointSeparable.Statement)
    (hChart : SpecChart.Statement) : ChowFormSectionVertical.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Vertical».«ChowFormSectionVertical».«of_chartPoint_secPoint_specChart» := P2M_GroundTheory_Heights__Heights_Vertical_ChowFormSectionVertical_of_chartPoint_secPoint_specChart_58f81490439f
