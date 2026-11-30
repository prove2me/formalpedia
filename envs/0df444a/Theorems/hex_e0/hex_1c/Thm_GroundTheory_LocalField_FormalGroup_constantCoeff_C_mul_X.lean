-- Prove2me | Theorems.hex_e0.hex_1c.Thm_GroundTheory_LocalField_FormalGroup_constantCoeff_C_mul_X
-- name    : GroundTheory.LocalField.FormalGroup.constantCoeff_C_mul_X
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:48:30.947415+00:00
-- url     : https://prove2.me/theorems/e01cdec1-1b80-5fbf-8e31-92723bc94737
-- title:
--   Formal Group: constant Coeff C mul X
-- statement:
--   The Formal Group construction uses the constant Coeff C mul X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/OverUnramified.lean#L71-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/OverUnramified.lean#L71-L74

import Mathlib
import Definitions.hex_bf.hex_ba.Def_GroundTheory_LocalFields_FormalGroups_FrobeniusTwist
import Definitions.hex_52.hex_7c.Def_GroundTheory_LocalFields_FormalGroups_TwistedLift
import Definitions.hex_01.hex_00.Def_GroundTheory_LocalFields_FormalGroups_OverUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField GroundTheory.LocalField.FormalGroup
open MvPowerSeries IsLocalRing
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] (σ : B →ₐ[A] B)

theorem GroundTheory.LocalField.FormalGroup.constantCoeff_C_mul_X {R : Type*} [CommRing R] (a : R) :
    constantCoeff (PowerSeries.C a * PowerSeries.X : MvPowerSeries Unit R) = 0 := by sorry
