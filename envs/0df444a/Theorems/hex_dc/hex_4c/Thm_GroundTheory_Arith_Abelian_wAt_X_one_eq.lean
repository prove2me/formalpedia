-- Prove2me | Theorems.hex_dc.hex_4c.Thm_GroundTheory_Arith_Abelian_wAt_X_one_eq
-- name    : GroundTheory.Arith.Abelian.wAt_X_one_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:49:59.561497+00:00
-- url     : https://prove2.me/theorems/dc4ca8ee-406b-5d45-9e19-b4f793f2ebf0
-- title:
--   Abelian: w At X one eq
-- statement:
--   The Abelian construction uses the w At X one eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L402-L406
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L402-L406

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

theorem GroundTheory.Arith.Abelian.wAt_X_one_eq : wAt W (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) =
    addSlope W * MvPowerSeries.X 1 + addIntercept W := by sorry
