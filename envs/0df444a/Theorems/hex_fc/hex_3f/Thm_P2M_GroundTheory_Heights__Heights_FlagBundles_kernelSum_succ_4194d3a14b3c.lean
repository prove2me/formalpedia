-- Prove2me | Theorems.hex_fc.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_kernelSum_succ_4194d3a14b3c
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_kernelSum_succ_4194d3a14b3c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:07:26.682713+00:00
-- url     : https://prove2.me/theorems/fc3faed9-1bf0-41ce-ad60-dfabb2ed9cef
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles kernel Sum succ 4194d3a14b3c: P2 M Ground Theory Heights  Heights Flag Bundles kernel Sum succ 4194d3a14b3c
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles kernel Sum succ 4194d3a14b3c construction uses the P2 M Ground Theory Heights  Heights Flag Bundles kernel Sum succ 4194d3a14b3c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PGKernelIdentity.lean#L19-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PGKernelIdentity.lean#L19-L30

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
variable {S : Type*} [CommRing S]

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_kernelSum_succ_4194d3a14b3c (a b : S) (k : ℕ) :
    kernelSum a b (k + 1) =
      b ^ 2 * kernelSum a b k + (a ^ (2 * k + 1) * b - a ^ (2 * k) * b ^ 2) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«kernelSum_succ» := P2M_GroundTheory_Heights__Heights_FlagBundles_kernelSum_succ_4194d3a14b3c
