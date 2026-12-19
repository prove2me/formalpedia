-- Prove2me | Theorems.hex_df.hex_ee.Thm_GlobalTheory_T_coefficient_congruence_of_twisted_values
-- name    : GlobalTheory.T.coefficient_congruence_of_twisted_values
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T15:28:23.764924+00:00
-- url     : https://prove2.me/theorems/dfee0258-c1eb-51c8-a104-68223434f5d8
-- title:
--   T: coefficient congruence of twisted values
-- statement:
--   The T construction uses the coefficient congruence of twisted values property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoefficientCongruenceOfTwistedValuesStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoefficientCongruenceOfTwistedValuesStatement.lean#L6-L7

import Mathlib
import Definitions.hex_b7.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoefficientCongruenceOfTwistedValues
import Definitions.hex_d6.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotZeroChi
import Definitions.hex_b7.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoefficientCongruenceOfTwistedValuesStatement
import Theorems.hex_e4.hex_8b.Thm_GlobalTheory_Published_DeRhamPotSemistable_coeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.Ord2 UpperTheory.V.HV Formalism.ConjugateSelfDual PowerSeries
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.coefficient_congruence_of_twisted_values : ∀ (l : ℕ) [Fact l.Prime] (c : Coef l) (F : PowerSeries (Qbar l)) (k m₁ : ℕ), (∀ n, F.coeff n ∈ c.O) → (∀ m, m₁ ≤ m → ∀ z : Qbar l, IsPrimitiveRoot z (l ^ m) → Cg k (tval F (l ^ (3 * m)) z) 0) → ∀ n, Cg k (F.coeff n) 0 := by sorry
