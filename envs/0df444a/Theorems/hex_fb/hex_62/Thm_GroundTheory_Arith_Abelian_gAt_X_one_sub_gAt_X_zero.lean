-- Prove2me | Theorems.hex_fb.hex_62.Thm_GroundTheory_Arith_Abelian_gAt_X_one_sub_gAt_X_zero
-- name    : GroundTheory.Arith.Abelian.gAt_X_one_sub_gAt_X_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:39:49.396556+00:00
-- url     : https://prove2.me/theorems/fb620132-4314-59b3-b83d-023da54ddf48
-- title:
--   Abelian: g At X one sub g At X zero
-- statement:
--   The Abelian construction uses the g At X one sub g At X zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L443-L446
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L443-L446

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

theorem GroundTheory.Arith.Abelian.gAt_X_one_sub_gAt_X_zero :
    gAt W (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) - gAt W (MvPowerSeries.X 0) =
      (MvPowerSeries.X 1 - MvPowerSeries.X 0) * divDiff (formalG W) := by sorry
