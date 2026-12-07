-- Prove2me | Theorems.hex_df.hex_46.Thm_GlobalTheory_CxForm_RealPull_cjCoef_bas
-- name    : GlobalTheory.CxForm.RealPull.cjCoef_bas
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T19:18:55.722662+00:00
-- url     : https://prove2.me/theorems/df4659e9-626e-5532-9ff6-ce346c7bb2d6
-- title:
--   Real Pull: cj Coef bas
-- statement:
--   The Real Pull construction uses the cj Coef bas property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackPreservesRealForm.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackPreservesRealForm.lean#L27-L31

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_59.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPreservesRealForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.CxForm Matrix
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.GoodMetric (coordVec)
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.RealPull
variable {n m : ℕ}

theorem GlobalTheory.CxForm.RealPull.cjCoef_bas (S : Finset (Fin (n + n))) : cjCoef n (bas n S) = bas n S := by sorry
