-- Prove2me | Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
-- name    : GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T04:53:51.385514+00:00
-- url     : https://prove2.me/theorems/fc08f0ce-62cb-43dc-a0cd-c7224e420fd5
-- title:
--   Iso: of Is Unit hom
-- statement:
--   The Iso construction uses the of Is Unit hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/Basics.lean#L479-L480
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/Basics.lean#L479-L480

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

theorem GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom (f : Hom F G) (hf : IsUnit (PowerSeries.coeff 1 f.toPowerSeries)) :
    (ofIsUnit f hf).hom = f := by sorry

attribute [defeq] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
