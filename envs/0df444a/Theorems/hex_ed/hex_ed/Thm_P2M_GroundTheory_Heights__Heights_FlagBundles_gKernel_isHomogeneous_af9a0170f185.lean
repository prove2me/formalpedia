-- Prove2me | Theorems.hex_ed.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_gKernel_isHomogeneous_af9a0170f185
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_gKernel_isHomogeneous_af9a0170f185
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:42:51.898051+00:00
-- url     : https://prove2.me/theorems/ededa1c0-d16b-445c-9f98-08d1365d0d1b
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles g Kernel is Homogeneous af9a0170f185: P2 M Ground Theory Heights  Heights Flag Bundles g Kernel is Homogeneous af9a0170f185
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles g Kernel is Homogeneous af9a0170f185 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles g Kernel is Homogeneous af9a0170f185 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PGKernelIdentity.lean#L84-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PGKernelIdentity.lean#L84-L94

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

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_gKernel_isHomogeneous_af9a0170f185 (R : Type*) [CommRing R] (k : ℕ) :
    (gKernel R k).IsHomogeneous (2 * k) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«gKernel_isHomogeneous» := P2M_GroundTheory_Heights__Heights_FlagBundles_gKernel_isHomogeneous_af9a0170f185
