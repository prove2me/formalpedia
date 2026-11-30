-- Prove2me | Theorems.hex_e3.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_eval_gKernel_710f0b68f9a0
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_eval_gKernel_710f0b68f9a0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:42:59.441428+00:00
-- url     : https://prove2.me/theorems/e3cb4aa4-0fe4-5da9-9538-1f4bb0be3d8f
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles eval g Kernel 710f0b68f9a0: P2 M Ground Theory Heights  Heights Flag Bundles eval g Kernel 710f0b68f9a0
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles eval g Kernel 710f0b68f9a0 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles eval g Kernel 710f0b68f9a0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PGKernelIdentity.lean#L79-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PGKernelIdentity.lean#L79-L82

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_cf.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PGKernelIdentity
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

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_eval_gKernel_710f0b68f9a0 {R : Type*} [CommRing R] (k : ℕ) (a b : R) :
    eval ![a, b] (gKernel R k) = kernelSum a b k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«eval_gKernel» := P2M_GroundTheory_Heights__Heights_FlagBundles_eval_gKernel_710f0b68f9a0
