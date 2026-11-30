-- Prove2me | Theorems.hex_e7.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_zonalKernel_of_le_17fd7e6d2d40
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_zonalKernel_of_le_17fd7e6d2d40
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:43:27.914811+00:00
-- url     : https://prove2.me/theorems/e7d98f7a-418f-5980-b903-58fd1071eec0
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles zonal Kernel of le 17fd7e6d2d40: P2 M Ground Theory Heights  Heights Flag Bundles zonal Kernel of le 17fd7e6d2d40
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles zonal Kernel of le 17fd7e6d2d40 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles zonal Kernel of le 17fd7e6d2d40 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/ZonalPairingCalculus.lean#L62-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/ZonalPairingCalculus.lean#L62-L73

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

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_zonalKernel_of_le_17fd7e6d2d40 {x y : ℝ} (hx : -1 < x) (hy : y < 1) (hyx : y ≤ x) :
    zonalKernel x y = (1 / 2) * Real.log (1 + x) + (1 / 2) * Real.log (1 - y) - Real.log 2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«zonalKernel_of_le» := P2M_GroundTheory_Heights__Heights_FlagBundles_zonalKernel_of_le_17fd7e6d2d40
