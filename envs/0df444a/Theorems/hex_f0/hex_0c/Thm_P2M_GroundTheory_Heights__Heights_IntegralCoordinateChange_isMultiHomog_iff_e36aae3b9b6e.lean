-- Prove2me | Theorems.hex_f0.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_isMultiHomog_iff_e36aae3b9b6e
-- name    : P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_isMultiHomog_iff_e36aae3b9b6e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:42:01.05229+00:00
-- url     : https://prove2.me/theorems/f00ca0fd-f93a-53b7-afdb-262be1a4c0e3
-- title:
--   P2 M Ground Theory Heights  Heights Integral Coordinate Change is Multi Homog iff e36aae3b9b6e: P2 M Ground Theory Heights  Heights Integral Coordinate Change is Multi Homog iff e36aae3b9b6e
-- statement:
--   The P2 M Ground Theory Heights  Heights Integral Coordinate Change is Multi Homog iff e36aae3b9b6e construction uses the P2 M Ground Theory Heights  Heights Integral Coordinate Change is Multi Homog iff e36aae3b9b6e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PIntCoordChange.lean#L81-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PIntCoordChange.lean#L81-L90

import Mathlib
import Definitions.hex_9a.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordChange
import Definitions.hex_b6.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordGeoNum
import Definitions.hex_40.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordArInt
import Definitions.hex_ba.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialMultAt
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_d0.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PIntCoordChange
import Theorems.hex_1c.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_Bridge_isMultiHomog_iff_c75df70a60fa
import Theorems.hex_98.hex_23.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_isMultiHomog_iff_56fd6da73725
import Theorems.hex_ea.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_LatticeModel_isMultiHomog_iff_98f435e2c05f
import Theorems.hex_10.hex_06.Thm_P2M_GroundTheory_Heights__Heights_isMultiHomog_iff_4e11cc8773b5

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
omit [DecidableEq T]

theorem P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_isMultiHomog_iff_e36aae3b9b6e (f : MRing (dualBlocks T)) (d : Unit → ℕ) :
    Geo.IsMultiHomog f d ↔ f.IsHomogeneous (d ()) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IntegralCoordinateChange».«isMultiHomog_iff» := P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_isMultiHomog_iff_e36aae3b9b6e
