-- Prove2me | Theorems.hex_ef.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_exists_eq_sq_sub_one_mul_697db67acaae
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_exists_eq_sq_sub_one_mul_697db67acaae
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:42:28.282056+00:00
-- url     : https://prove2.me/theorems/efbcee07-195d-42c6-a647-94bafed03b74
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles exists eq sq sub one mul 697db67acaae: P2 M Ground Theory Heights  Heights Flag Bundles exists eq sq sub one mul 697db67acaae
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles exists eq sq sub one mul 697db67acaae construction uses the P2 M Ground Theory Heights  Heights Flag Bundles exists eq sq sub one mul 697db67acaae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/ZonalPairingCalculus.lean#L48-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/ZonalPairingCalculus.lean#L48-L60

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_24.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_ZonalPairingCalculus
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
open Polynomial MeasureTheory Set
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_exists_eq_sq_sub_one_mul_697db67acaae (G : ℝ[X]) (hm : G.eval (-1) = 0) (hp : G.eval 1 = 0) :
    ∃ w : ℝ[X], G = (X ^ 2 - C 1) * w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«exists_eq_sq_sub_one_mul» := P2M_GroundTheory_Heights__Heights_FlagBundles_exists_eq_sq_sub_one_mul_697db67acaae
