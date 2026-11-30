-- Prove2me | Theorems.hex_e3.hex_da.Thm_GroundTheory_Arith_Abelian_MaxIdealPoint_val_neg
-- name    : GroundTheory.Arith.Abelian.MaxIdealPoint.val_neg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:21:02.706124+00:00
-- url     : https://prove2.me/theorems/e3daf453-dbfc-5487-90d5-5480b5e76fcf
-- title:
--   Max Ideal Point: val neg
-- statement:
--   The Max Ideal Point construction uses the val neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroupIdeal.lean#L185-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroupIdeal.lean#L185-L187

import Mathlib
import Definitions.hex_a3.hex_10.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupInverse
import Definitions.hex_ed.hex_3b.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
noncomputable section
variable {𝒪 : Type*} [CommRing 𝒪] [IsLocalRing 𝒪]
variable [IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪]
variable {F : FormalGroup 𝒪}
open GroundTheory.Arith.Abelian.MaxIdealPoint

theorem GroundTheory.Arith.Abelian.MaxIdealPoint.val_neg (x : MaxIdealPoint F) :
    (-x).val = psEvalAt (GroundTheory.LocalField.FormalGroup.inv F : MvPowerSeries Unit 𝒪) fun _ => x.val := by sorry
