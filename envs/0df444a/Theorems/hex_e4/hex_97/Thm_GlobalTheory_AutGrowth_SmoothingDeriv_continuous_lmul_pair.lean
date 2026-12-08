-- Prove2me | Theorems.hex_e4.hex_97.Thm_GlobalTheory_AutGrowth_SmoothingDeriv_continuous_lmul_pair
-- name    : GlobalTheory.AutGrowth.SmoothingDeriv.continuous_lmul_pair
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T02:09:30.412233+00:00
-- url     : https://prove2.me/theorems/e4976c71-90fa-504e-988a-6805165e9c23
-- title:
--   Smoothing Deriv: continuous lmul pair
-- statement:
--   The Smoothing Deriv construction uses the continuous lmul pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieDerivativeRealLieSmoothingEqDensity.lean#L85-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieDerivativeRealLieSmoothingEqDensity.lean#L85-L87

import Mathlib
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_d5.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieDerivativeRealLieSmoothingEqDensity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.AutGrowth
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
open GlobalTheory.AutGrowth.SmoothingDeriv
omit [IsTotallyComplex E]

theorem GlobalTheory.AutGrowth.SmoothingDeriv.continuous_lmul_pair : Continuous fun p : Lie E a × Lie E a => lmul p.1 p.2 := by sorry
