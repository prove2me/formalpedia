-- Prove2me | Theorems.hex_e2.hex_07.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveSectionQuotientFinite_charZero_731492a89249
-- name    : P2M_GroundTheory_Heights__Heights_Targets_CurveSectionQuotientFinite_charZero_731492a89249
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T09:32:03.251175+00:00
-- url     : https://prove2.me/theorems/e207a0fe-8b3c-5d61-82e7-62ddf539248e
-- title:
--   P2 M Ground Theory Heights  Heights Targets Curve Section Quotient Finite char Zero 731492a89249: P2 M Ground Theory Heights  Heights Targets Curve Section Quotient Finite char Zero 731492a89249
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Curve Section Quotient Finite char Zero 731492a89249 construction uses the P2 M Ground Theory Heights  Heights Targets Curve Section Quotient Finite char Zero 731492a89249 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveSectionQuotFinite.lean#L25-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PCurveSectionQuotFinite.lean#L25-L32

import Mathlib
import Definitions.hex_6e.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveVertIndexSteps
import Definitions.hex_47.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_CurveCountObjects
import Definitions.hex_e4.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftBirationalAmple
import Definitions.hex_44.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionLatticeFinite
import Definitions.hex_e5.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AssemblyBase
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_e9.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCurveCharts
import Definitions.hex_89.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFnFieldTrdeg
import Definitions.hex_fb.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCurveSectionQuotFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.CoordinateConeArithVar
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.CurveSectionQuotientFinite
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
omit [Fintype K] [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Targets_CurveSectionQuotientFinite_charZero_731492a89249 (y : (Σ k, ι k) → Ω) (hP : IsHorizontal (mCoordIdeal y)) : CharZero Ω := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«CurveSectionQuotientFinite».«charZero» := P2M_GroundTheory_Heights__Heights_Targets_CurveSectionQuotientFinite_charZero_731492a89249
