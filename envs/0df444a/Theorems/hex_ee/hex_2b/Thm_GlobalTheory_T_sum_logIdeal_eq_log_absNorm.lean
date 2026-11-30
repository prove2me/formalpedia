-- Prove2me | Theorems.hex_ee.hex_2b.Thm_GlobalTheory_T_sum_logIdeal_eq_log_absNorm
-- name    : GlobalTheory.T.sum_logIdeal_eq_log_absNorm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:39:02.902792+00:00
-- url     : https://prove2.me/theorems/ee2b24f8-5596-59f4-9636-6c40d6955302
-- title:
--   T: sum log Ideal eq log abs Norm
-- statement:
--   The T construction uses the sum log Ideal eq log abs Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/SumLogIdealEqLogAbsNormStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/SumLogIdealEqLogAbsNormStatement.lean#L7-L8

import Mathlib
import Definitions.hex_8c.hex_15.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SumLogIdealEqLogAbsNorm
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_9b.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SumLogIdealEqLogAbsNormStatement
import Theorems.hex_46.hex_5f.Thm_PositivityTheory_Xgf_sum_logIdeal_eq_log_absNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.sum_logIdeal_eq_log_absNorm : ∀ (E : Type) [Field E] [NumberField E] (I : Ideal (𝓞 E)), I ≠ ⊥ → ∀ p : Nat.Primes, ∑ j : E →+* ℂ_[p], logIdeal (j.comp (algebraMap (𝓞 E) E)) I = Real.log ‖((Ideal.absNorm I : ℕ) : ℂ_[p])‖ := by sorry
