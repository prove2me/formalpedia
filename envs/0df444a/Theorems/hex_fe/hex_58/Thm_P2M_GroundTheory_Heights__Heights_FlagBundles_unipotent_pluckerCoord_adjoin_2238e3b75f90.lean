-- Prove2me | Theorems.hex_fe.hex_58.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_unipotent_pluckerCoord_adjoin_2238e3b75f90
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_unipotent_pluckerCoord_adjoin_2238e3b75f90
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:54:07.453152+00:00
-- url     : https://prove2.me/theorems/fe58bc07-38d9-46e1-a014-30d99d1c4c95
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles unipotent plucker Coord adjoin 2238e3b75f90: P2 M Ground Theory Heights  Heights Flag Bundles unipotent plucker Coord adjoin 2238e3b75f90
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles unipotent plucker Coord adjoin 2238e3b75f90 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles unipotent plucker Coord adjoin 2238e3b75f90 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PUnipotentCoordinates.lean#L77-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PUnipotentCoordinates.lean#L77-L85

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_36.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PUnipotentCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MvPolynomial Finset
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_unipotent_pluckerCoord_adjoin_2238e3b75f90 (R : Type) [CommRing R] (N : ℕ) :
    Algebra.adjoin R (Set.range fun x : Fin (N + 1) × Finset (Fin N) =>
        pluckerCoord (firstRows (genericUnipotent R N) x.1.val (Nat.le_of_lt_succ x.1.isLt)) x.2) =
      ⊤ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«unipotent_pluckerCoord_adjoin» := P2M_GroundTheory_Heights__Heights_FlagBundles_unipotent_pluckerCoord_adjoin_2238e3b75f90
