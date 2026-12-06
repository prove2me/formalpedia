-- Prove2me | Theorems.hex_f3.hex_2f.Thm_GlobalTheory_T_padic_integral_iff_denominator
-- name    : GlobalTheory.T.padic_integral_iff_denominator
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:02:51.133213+00:00
-- url     : https://prove2.me/theorems/f32f9a03-929d-5b79-829d-a252ab0f6cbf
-- title:
--   T: padic integral iff denominator
-- statement:
--   The T construction uses the padic integral iff denominator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/PadicIntegralIffDenominatorStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/PadicIntegralIffDenominatorStatement.lean#L8-L9

import Mathlib
import Definitions.hex_ab.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PadicIntegralIffDenominator
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_cd.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PadicIntegralIffDenominatorStatement
import Theorems.hex_89.hex_e2.Thm_GlobalTheory_CompanionTheory_Relay_padic_integral_iff_denominator
import Theorems.hex_24.hex_62.Thm_PositivityTheory_Xgf_padic_integral_iff_denominator

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.padic_integral_iff_denominator : ∀ (E : Type) [Field E] [NumberField E] (p : Nat.Primes) (x : E), ((∀ j : E →+* ℂ_[p], ‖j x‖ ≤ 1) ↔ ∃ (n : ℕ) (a : 𝓞 E), ¬ (p : ℕ) ∣ n ∧ (n : E) * x = a) := by sorry
