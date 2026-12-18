-- Prove2me | Theorems.hex_f1.hex_92.Thm_GlobalTheory_RSnmGood_mspanR_le_goodFns
-- name    : GlobalTheory.RSnmGood.mspanR_le_goodFns
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:15:23.877283+00:00
-- url     : https://prove2.me/theorems/f1924901-ab67-5c6e-a169-3dae651cdc77
-- title:
--   RSnm Good: mspan R le good Fns
-- statement:
--   The RSnm Good construction uses the mspan R le good Fns property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RsIntegralEntireGood.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RsIntegralEntireGood.lean#L34-L37

import Mathlib
import Definitions.hex_6f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RsIntegralEntireTheta
import Definitions.hex_f3.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspFormSmoothSpanNormLeShortRationalVector
import Definitions.hex_b0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InverseTransposeMemCuspFormRapidKernelSpanContra
import Definitions.hex_77.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KernelOperatorIntegrableContinuousSmooth
import Definitions.hex_df.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodSmoothDecayModerateGrowthRightTranslate
import Definitions.hex_e1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RsIntegralEntireGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.RSnmGood
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.RSnmGood.mspanR_le_goodFns (ha : 0 < a) {π : CuspSub E a} (hπ : π.IsUnitary) :
    GlobalTheory.JSW.mspanR π ≤ GlobalTheory.RSnm.goodFns a := by sorry
