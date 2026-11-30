-- Prove2me | Theorems.hex_f2.hex_27.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_coeff_muPow_rhoBlock_b7e37d4ed2e2
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_coeff_muPow_rhoBlock_b7e37d4ed2e2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:21:51.273528+00:00
-- url     : https://prove2.me/theorems/f227e9f6-3511-4e35-b396-5772bc209acf
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu One coeff mu Pow rho Block b7e37d4ed2e2: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu One coeff mu Pow rho Block b7
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu One coeff mu Pow rho Block b7e37d4ed2e2 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Int Mu One coeff mu Pow rho Block b7e37d4ed2e2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuOneCoeff.lean#L43-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagIntMuOneCoeff.lean#L43-L126

import Mathlib
import Definitions.hex_a1.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_PermFinTwoUniv
import Definitions.hex_50.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuOneDet
import Definitions.hex_61.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuOneCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuOne
open MvPolynomial Finset

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_coeff_muPow_rhoBlock_b7e37d4ed2e2 (j m : ℕ) (σ : Equiv.Perm (Fin (j + m))) :
    coeff (rhoPerm (j + m) σ)
        (muPoly Unit (j + m) j ^ (j * m) * monomial (rhoBlock Unit (j + m) j) 1) =
      ((j * m).factorial : ℚ) * ∏ i, flagMat j m i (σ i) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagIntMuOne».«coeff_muPow_rhoBlock» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_coeff_muPow_rhoBlock_b7e37d4ed2e2
