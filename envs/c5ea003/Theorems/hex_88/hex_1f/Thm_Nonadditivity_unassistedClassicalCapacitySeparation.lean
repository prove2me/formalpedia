-- Prove2me | Theorems.hex_88.hex_1f.Thm_Nonadditivity_unassistedClassicalCapacitySeparation
-- name    : Nonadditivity.unassistedClassicalCapacitySeparation
-- status  : Open
-- author  : @JWang226
-- created : 2026-12-03T18:32:57.947321+00:00
-- url     : https://prove2.me/theorems/881ff72a-0bde-5342-9fc9-7f08a8819981
-- title:
--   Classical capacity is strictly superadditive for a fixed pair of finite quantum channels
-- statement:
--   There exist two finite Kraus channels $T,S$ for which the sum of their regularized Holevo capacities is strictly below both the one-use Holevo information and the regularized Holevo capacity of their tensor product. The same channels witness both inequalities.
--
--   The [deterministic construction](https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/e7e394f973785591869ffb35f8f54025a2c73d06/lean/CapacityGap/DeterministicSeparation.lean) in the accompanying Lean repository supplies explicit witnesses for this existence theorem. For a fixed prime $p$ with $\ln p\ge 10^8$ and each sufficiently large even number $m$ of displacement coordinates, one use of the pair has [measured Bell information](https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/e7e394f973785591869ffb35f8f54025a2c73d06/lean/CapacityGap/DeterministicMeasuredSeparation.lean) at least $m/(4p^{128})$ bits above the sum of the two separate capacities. The repository records [Comparator, Lean, and nanoda verification](https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/e7e394f973785591869ffb35f8f54025a2c73d06/lean/verification/nonadditive/deterministic/receipts.json) for this strengthening.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/e7e394f973785591869ffb35f8f54025a2c73d06/lean/verification/MainChallenge.lean

import Definitions.hex_21.hex_63.Def_CapacityGap_RegularizedClassicalCapacity
open Nonadditivity.ActualConsequences

theorem Nonadditivity.unassistedClassicalCapacitySeparation :
    ∃ T S : FiniteQuantumChannel,
      T.regularizedHolevo + S.regularizedHolevo <
        (FiniteQuantumChannel.ofKraus (T.channel.tensor S.channel)).chi ∧
      T.regularizedHolevo + S.regularizedHolevo <
        (FiniteQuantumChannel.ofKraus (T.channel.tensor S.channel)).regularizedHolevo := by sorry
