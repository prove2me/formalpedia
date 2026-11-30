-- Prove2me | Theorems.hex_fc.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_hasDerivAt_eval_fst_897f4d164f4a
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_hasDerivAt_eval_fst_897f4d164f4a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:00:45.415988+00:00
-- url     : https://prove2.me/theorems/fc2dba42-7fd3-4066-a6e5-067ff114c68d
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles has Deriv At eval fst 897f4d164f4a: P2 M Ground Theory Heights  Heights Flag Bundles has Deriv At eval fst 897f4d164f4a
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles has Deriv At eval fst 897f4d164f4a construction uses the P2 M Ground Theory Heights  Heights Flag Bundles has Deriv At eval fst 897f4d164f4a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PGHatIdentity.lean#L20-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PGHatIdentity.lean#L20-L35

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

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_hasDerivAt_eval_fst_897f4d164f4a (P : MvPolynomial (Fin 2) ℝ) (s t : ℝ) :
    HasDerivAt (fun u => eval ![u, t] P) (eval ![s, t] (pderiv 0 P)) s := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«hasDerivAt_eval_fst» := P2M_GroundTheory_Heights__Heights_FlagBundles_hasDerivAt_eval_fst_897f4d164f4a
