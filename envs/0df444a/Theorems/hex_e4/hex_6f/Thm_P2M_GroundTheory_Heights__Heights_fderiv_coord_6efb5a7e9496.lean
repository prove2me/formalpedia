-- Prove2me | Theorems.hex_e4.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_fderiv_coord_6efb5a7e9496
-- name    : P2M_GroundTheory_Heights__Heights_fderiv_coord_6efb5a7e9496
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:31:02.277941+00:00
-- url     : https://prove2.me/theorems/e46fb837-2714-4c82-ad34-a11e641f238b
-- title:
--   P2 M Ground Theory Heights  Heights fderiv coord 6efb5a7e9496: P2 M Ground Theory Heights  Heights fderiv coord 6efb5a7e9496
-- statement:
--   The P2 M Ground Theory Heights  Heights fderiv coord 6efb5a7e9496 construction uses the P2 M Ground Theory Heights  Heights fderiv coord 6efb5a7e9496 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyChern.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudyChern.lean#L20-L22

import Mathlib
import Definitions.hex_14.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyMetric
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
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
open scoped ContDiff ComplexConjugate Matrix ComplexOrder
open Topology Set
noncomputable section
variable {N : ℕ}

theorem P2M_GroundTheory_Heights__Heights_fderiv_coord_6efb5a7e9496 (k : Fin N) (z : Fin N → ℂ) :
    fderiv ℝ (fun w : Fin N → ℂ => w k) z = ContinuousLinearMap.proj k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«fderiv_coord» := P2M_GroundTheory_Heights__Heights_fderiv_coord_6efb5a7e9496
