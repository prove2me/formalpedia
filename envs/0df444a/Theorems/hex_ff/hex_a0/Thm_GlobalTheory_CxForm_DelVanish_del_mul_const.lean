-- Prove2me | Theorems.hex_ff.hex_a0.Thm_GlobalTheory_CxForm_DelVanish_del_mul_const
-- name    : GlobalTheory.CxForm.DelVanish.del_mul_const
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T19:25:33.248044+00:00
-- url     : https://prove2.me/theorems/ffa068a7-5222-5a56-8eec-6ec917d5e7e6
-- title:
--   Del Vanish: del mul const
-- statement:
--   The Del Vanish construction uses the del mul const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicDelPullbackFderivFormEqZero.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicDelPullbackFderivFormEqZero.lean#L46-L48

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_7d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFormsMulClosed
import Definitions.hex_54.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelAtEqSumDOne
import Definitions.hex_29.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableAtReprPullbackHolomorphicFderiv
import Definitions.hex_37.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicDelPullbackFderivFormEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Matrix MeasureTheory Filter Topology
open GlobalTheory.HermFrame
open scoped ComplexOrder ContDiff ComplexConjugate
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.GoodMetric (coordVec)
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.DelVanish
variable {n : ℕ}

theorem GlobalTheory.CxForm.DelVanish.del_mul_const {f : V n → ℂ} {v : V n} (hf : DifferentiableAt ℝ f v) (k : ℂ) (e : V n) :
    del (fun w => f w * k) v e = del f v e * k := by sorry
