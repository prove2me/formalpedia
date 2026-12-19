-- Prove2me | Theorems.hex_db.hex_ff.Thm_UpperTheory_ConvolutionTheory_BW_nearDat
-- name    : UpperTheory.ConvolutionTheory.BW.nearDat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T01:04:06.187101+00:00
-- url     : https://prove2.me/theorems/dbffa5f2-c107-5dc5-bbe4-829d0fdc80ac
-- title:
--   BW: near Dat
-- statement:
--   The BW construction uses the near Dat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockHeckeSlices/CuspidalNormBounds/NearDat.lean#L105-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockHeckeSlices/CuspidalNormBounds/NearDat.lean#L105-L119

import Definitions.hex_a7.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_SliceShift
import Definitions.hex_74.hex_55.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_NearBlo
import Definitions.hex_50.hex_fe.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_ResTyp
import Definitions.hex_73.hex_aa.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_NearDat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField UpperTheory.ConvolutionTheory.BW
noncomputable section

theorem UpperTheory.ConvolutionTheory.BW.nearDat :
    ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E], UpperTheory.ConvolutionTheory.BW.NearDat E := by sorry
