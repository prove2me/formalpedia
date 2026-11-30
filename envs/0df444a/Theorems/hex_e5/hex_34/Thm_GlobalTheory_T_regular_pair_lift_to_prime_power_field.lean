-- Prove2me | Theorems.hex_e5.hex_34.Thm_GlobalTheory_T_regular_pair_lift_to_prime_power_field
-- name    : GlobalTheory.T.regular_pair_lift_to_prime_power_field
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:07:26.724231+00:00
-- url     : https://prove2.me/theorems/e534e1cc-7549-5362-a417-d7adad79b04d
-- title:
--   T: regular pair lift to prime power field
-- statement:
--   The T construction uses the regular pair lift to prime power field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RegularPairLiftToPrimePowerField.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RegularPairLiftToPrimePowerField.lean#L7-L8

import Mathlib
import Definitions.hex_c7.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlphaKernelDerivativeVanishes
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_f1.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularPairLiftToPrimePowerField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.regular_pair_lift_to_prime_power_field : ∀ q l m k : ℕ, 2 ≤ q → l.Prime → 0 < m → ¬ l ∣ m → Reg q m k → Reg (q ^ l) m (k * ∑ i ∈ Finset.range l, q ^ (m * i)) ∧ ∃ a, (k * ∑ i ∈ Finset.range l, q ^ (m * i)) * q ≡ (k * ∑ i ∈ Finset.range l, q ^ (m * i)) * (q ^ l) ^ a [MOD (q ^ l) ^ m - 1] := by sorry
