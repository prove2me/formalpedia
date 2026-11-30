-- Prove2me | Theorems.hex_f2.hex_dd.Thm_GroundTheory_LocalField_FormalGroup_Hom_toPowerSeries_neg
-- name    : GroundTheory.LocalField.FormalGroup.Hom.toPowerSeries_neg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:18:39.770385+00:00
-- url     : https://prove2.me/theorems/f2dd2fcc-e931-5beb-be10-a3197b1f688d
-- title:
--   Hom: to Power Series neg
-- statement:
--   The Hom construction uses the to Power Series neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/Basics.lean#L272-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/Basics.lean#L272-L273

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
open GroundTheory.LocalField.FormalGroup.Hom
variable [G.IsComm]

theorem GroundTheory.LocalField.FormalGroup.Hom.toPowerSeries_neg (f : Hom F G) :
    (-f).toPowerSeries = PowerSeries.subst f.toPowerSeries (inv G) := by sorry
