-- Prove2me | Theorems.hex_db.hex_85.Thm_GroundTheory_Arith_Abelian_constantCoeff_secantB
-- name    : GroundTheory.Arith.Abelian.constantCoeff_secantB
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:19:17.920192+00:00
-- url     : https://prove2.me/theorems/db85c673-f955-42ed-be0b-fee11c27de1e
-- title:
--   Abelian: constant Coeff secant B
-- statement:
--   The Abelian construction uses the constant Coeff secant B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L233-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroup.lean#L233-L235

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

theorem GroundTheory.Arith.Abelian.constantCoeff_secantB :
    MvPowerSeries.constantCoeff (secantB (W.map MvPowerSeries.C) (addSlope W)) = 1 := by sorry
