-- Prove2me | Theorems.hex_f1.hex_bb.Thm_GroundTheory_Arith_Abelian_two_le_order_addIntercept
-- name    : GroundTheory.Arith.Abelian.two_le_order_addIntercept
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:41:51.93733+00:00
-- url     : https://prove2.me/theorems/f1bb5f89-3a42-565a-8bbb-c6f375a63473
-- title:
--   Abelian: two le order add Intercept
-- statement:
--   The Abelian construction uses the two le order add Intercept property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L324-L328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L324-L328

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
variable {τ : Type*}

theorem GroundTheory.Arith.Abelian.two_le_order_addIntercept : (2 : ℕ∞) ≤ MvPowerSeries.order (addIntercept W) := by sorry
