-- Prove2me | Theorems.hex_e4.hex_9e.Thm_Formalism_BasicNotions_Host_sum_log_div_le_of_bad
-- name    : Formalism.BasicNotions.Host.sum_log_div_le_of_bad
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T18:40:30.701035+00:00
-- url     : https://prove2.me/theorems/e49e5989-fa4f-4c68-8681-50f204e05857
-- title:
--   Host: sum log div le of bad
-- statement:
--   The Host construction uses the sum log div le of bad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/BadCount.lean#L70-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimeDiscriminants/BadCount.lean#L70-L82

import Mathlib
import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_b2.hex_5c.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_BadPrimes
import Definitions.hex_dc.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLogDivSubOneLeThreeMulLogAddOne
import Definitions.hex_ca.hex_04.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_BadCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Host
variable {R : Ranks} (H : Host R)

theorem Formalism.BasicNotions.Host.sum_log_div_le_of_bad (B : ℕ) (S T : Finset ℕ) (hB : 3 ≤ B) (hS : S.card + 2 ≤ B) (hp : ∀ p ∈ T, p.Prime)
    (hT : ∀ p ∈ T, B < p → p ∈ Nat.primeFactors (2 * (discr H.E).natAbs) ∪ S) :
    ∑ p ∈ T, Real.log p / ((p : ℝ) - 1) ≤ 3 * Real.log B + 1 + 4 * Real.log H.rdE / B := by sorry
