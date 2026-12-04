-- Prove2me | Theorems.hex_f2.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordGeometricNumber_red_substR_85a5047f8af2
-- name    : P2M_GroundTheory_Heights__Heights_IntegralCoordGeometricNumber_red_substR_85a5047f8af2
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:00:45.405346+00:00
-- url     : https://prove2.me/theorems/f24fdcd9-4862-57db-86e5-ede90aab1df2
-- title:
--   P2 M Ground Theory Heights  Heights Integral Coord Geometric Number red subst R 85a5047f8af2: P2 M Ground Theory Heights  Heights Integral Coord Geometric Number red subst R 85a5047f8af2
-- statement:
--   The P2 M Ground Theory Heights  Heights Integral Coord Geometric Number red subst R 85a5047f8af2 construction uses the P2 M Ground Theory Heights  Heights Integral Coord Geometric Number red subst R 85a5047f8af2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PIntCoordGeoNum.lean#L94-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PIntCoordGeoNum.lean#L94-L103

import Mathlib
import Definitions.hex_b6.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordGeoNum
import Definitions.hex_08.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PIntCoordGeoNum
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
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.IntegralCoordGeometricNumber
variable {T T₂ : Type} [Fintype T] [DecidableEq T] [Fintype T₂] [DecidableEq T₂]
omit [Fintype T₂] [DecidableEq T] [DecidableEq T₂]

theorem P2M_GroundTheory_Heights__Heights_IntegralCoordGeometricNumber_red_substR_85a5047f8af2 (p : ℕ) (A : Matrix T T₂ ℤ) (f : MRingOver ℤ (dualBlocks T₂)) :
    MvPolynomial.map (Int.castRingHom (ZMod p)) (substR ℤ A f) =
      substR (ZMod p) A (MvPolynomial.map (Int.castRingHom (ZMod p)) f) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IntegralCoordGeometricNumber».«red_substR» := P2M_GroundTheory_Heights__Heights_IntegralCoordGeometricNumber_red_substR_85a5047f8af2
