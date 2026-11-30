-- Prove2me | Theorems.hex_e8.hex_68.Thm_Erdos274_Step4Closure_sum_le_sOrd
-- name    : Erdos274.Step4Closure.sum_le_sOrd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:12:47.256079+00:00
-- url     : https://prove2.me/theorems/e86865a9-fae8-44b5-802e-3675779d6b36
-- title:
--   Step4 Closure: sum le s Ord
-- statement:
--   `∑_{q ∈ Q} q^{−ord_p q} ≤ S_p` for a set of primes `q < p`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4Closure.lean#L142-L148
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Step4Closure.lean#L142-L148

module
public import Definitions.hex_f5.hex_8a.Def_Erdos274_KnownCases_Solvable_CoveringWeights
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Definitions.hex_91.hex_d3.Def_Erdos274_KnownCases_Solvable_Step4Closure
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.Step4Closure
open Set QuotientShadow ExpWeight ApexCharging DivisorWeight SevenJoin PrimeOrder
open scoped ENNReal NNReal
universe u v

theorem Erdos274.Step4Closure.sum_le_sOrd {p : ℕ} {Q : Finset ℕ} (hQ : ∀ x ∈ Q, x.Prime ∧ x < p) :
    ∑ x ∈ Q, ((x : ℝ) ^ ordMod p x)⁻¹ ≤ (sOrd p : ℝ) := by sorry
