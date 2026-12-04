-- Prove2me | Theorems.hex_eb.hex_05.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_isSmoothHerm_intCoordLine_f77a15b990df
-- name    : P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_isSmoothHerm_intCoordLine_f77a15b990df
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:39:21.947843+00:00
-- url     : https://prove2.me/theorems/eb05e7f7-f7a4-5a70-8062-77116a300f0c
-- title:
--   P2 M Ground Theory Heights  Heights Integral Coordinate Change is Smooth Herm int Coord Line f77a15b990df: P2 M Ground Theory Heights  Heights Integral Coordinate Change is Smooth Herm int Coord Line
-- statement:
--   The P2 M Ground Theory Heights  Heights Integral Coordinate Change is Smooth Herm int Coord Line f77a15b990df construction uses the P2 M Ground Theory Heights  Heights Integral Coordinate Change is Smooth Herm int Coord Line f77a15b990df property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PIntCoordChange.lean#L225-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PIntCoordChange.lean#L225-L228

import Mathlib
import Definitions.hex_9a.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordChange
import Definitions.hex_b6.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordGeoNum
import Definitions.hex_40.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordArInt
import Definitions.hex_ba.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialMultAt
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_d0.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PIntCoordChange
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.IntegralCoordinateChange
variable {T T₂ : Type} [Fintype T] [DecidableEq T] [Fintype T₂] [DecidableEq T₂]
omit [DecidableEq T₂]

theorem P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_isSmoothHerm_intCoordLine_f77a15b990df (A : Matrix T T₂ ℤ) (hA : ∃ B : Matrix T₂ T ℤ, A * B = 1)
    {L : ReciprocityTheory.ChartRestriction.G.Geo.HermLine (dualBlocks T₂)} (hL : Geo.IsSmoothHerm L) :
    Geo.IsSmoothHerm (intCoordLine A hA L) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IntegralCoordinateChange».«isSmoothHerm_intCoordLine» := P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_isSmoothHerm_intCoordLine_f77a15b990df
