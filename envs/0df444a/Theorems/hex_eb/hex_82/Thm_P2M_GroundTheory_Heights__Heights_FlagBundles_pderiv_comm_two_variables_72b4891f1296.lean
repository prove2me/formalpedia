-- Prove2me | Theorems.hex_eb.hex_82.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_pderiv_comm_two_variables_72b4891f1296
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_pderiv_comm_two_variables_72b4891f1296
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:42:00.121151+00:00
-- url     : https://prove2.me/theorems/eb827e86-ece7-5f5c-82b1-c04f46ff4388
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles pderiv comm two variables 72b4891f1296: P2 M Ground Theory Heights  Heights Flag Bundles pderiv comm two variables 72b4891f1296
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles pderiv comm two variables 72b4891f1296 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles pderiv comm two variables 72b4891f1296 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PGHatIdentity.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PGHatIdentity.lean#L11-L18

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_61.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PGHatIdentity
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
open MvPolynomial
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_pderiv_comm_two_variables_72b4891f1296 (i j : Fin 2) (P : MvPolynomial (Fin 2) ℝ) :
    pderiv i (pderiv j P) = pderiv j (pderiv i P) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«pderiv_comm_two_variables» := P2M_GroundTheory_Heights__Heights_FlagBundles_pderiv_comm_two_variables_72b4891f1296
