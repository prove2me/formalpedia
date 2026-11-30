-- Prove2me | Theorems.hex_df.hex_ba.Thm_GroundTheory_Arith_Abelian_wAt_eq_mul_gAt
-- name    : GroundTheory.Arith.Abelian.wAt_eq_mul_gAt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:40:47.010239+00:00
-- url     : https://prove2.me/theorems/dfbae34c-9c46-5467-a632-7eaaef243a0d
-- title:
--   Abelian: w At eq mul g At
-- statement:
--   The Abelian construction uses the w At eq mul g At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L416-L420
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L416-L420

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

theorem GroundTheory.Arith.Abelian.wAt_eq_mul_gAt {τ : Type*} {u : MvPowerSeries τ R}
    (hu : MvPowerSeries.constantCoeff u = 0) : wAt W u = u * gAt W u := by sorry
