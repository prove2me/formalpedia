-- Prove2me | Theorems.hex_ef.hex_63.Thm_GroundTheory_Arith_Abelian_map_C_comp
-- name    : GroundTheory.Arith.Abelian.map_C_comp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:40:35.449586+00:00
-- url     : https://prove2.me/theorems/ef6301c7-1b68-5f1f-8f55-6421b28c7bee
-- title:
--   Abelian: map C comp
-- statement:
--   The Abelian construction uses the map C comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L265-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L265-L270

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_a5.hex_57.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open PowerSeries
noncomputable section
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
variable {S : Type*} [CommRing S] (f : R →+* S)

theorem GroundTheory.Arith.Abelian.map_C_comp : (W.map MvPowerSeries.C).map (MvPowerSeries.map (σ := Fin 2) f) =
    (W.map f).map MvPowerSeries.C := by sorry
