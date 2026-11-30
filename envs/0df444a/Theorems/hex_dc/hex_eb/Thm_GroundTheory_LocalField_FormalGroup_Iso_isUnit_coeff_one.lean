-- Prove2me | Theorems.hex_dc.hex_eb.Thm_GroundTheory_LocalField_FormalGroup_Iso_isUnit_coeff_one
-- name    : GroundTheory.LocalField.FormalGroup.Iso.isUnit_coeff_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:48:29.203586+00:00
-- url     : https://prove2.me/theorems/dceba321-e715-4988-8776-6e9bba0f1bf1
-- title:
--   Iso: is Unit coeff one
-- statement:
--   The Iso construction uses the is Unit coeff one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/Basics.lean#L449-L452
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/Basics.lean#L449-L452

import Mathlib
import Definitions.hex_e0.hex_ce.Def_GroundTheory_LocalFields_FormalGroups_Inverse
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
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
open MvPowerSeries
variable {R : Type*} [CommRing R]
variable {F G H : FormalGroup R}
open GroundTheory.LocalField.FormalGroup.Iso

theorem GroundTheory.LocalField.FormalGroup.Iso.isUnit_coeff_one (e : Iso F G) : IsUnit (PowerSeries.coeff 1 e.hom.toPowerSeries) := by sorry
