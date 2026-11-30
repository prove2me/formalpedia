-- Prove2me | Theorems.hex_de.hex_0d.Thm_GroundTheory_Arith_Abelian_mul_invOfUnit_one
-- name    : GroundTheory.Arith.Abelian.mul_invOfUnit_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T06:11:19.760752+00:00
-- url     : https://prove2.me/theorems/de0d590f-2171-4b4e-be30-f470abf9b5ec
-- title:
--   Abelian: mul inv Of Unit one
-- statement:
--   The Abelian construction uses the mul inv Of Unit one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L166-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L166-L168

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

theorem GroundTheory.Arith.Abelian.mul_invOfUnit_one {σ : Type*} {φ : MvPowerSeries σ R} (h : MvPowerSeries.constantCoeff φ = 1) :
    φ * MvPowerSeries.invOfUnit φ 1 = 1 := by sorry
