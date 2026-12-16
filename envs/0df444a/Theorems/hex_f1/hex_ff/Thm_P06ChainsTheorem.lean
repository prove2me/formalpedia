-- Prove2me | Theorems.hex_f1.hex_ff.Thm_P06ChainsTheorem
-- name    : P06ChainsTheorem
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-15T23:48:52.33366+00:00
-- url     : https://prove2.me/theorems/f1ffdca4-9b92-5498-97c4-a6a0ea0a747f
-- title:
--   The exact universal concavity stride for independent chains
-- statement:
--   For arbitrary real prefix rewards on independent chains of length at most L (L positive), the strides for which every exact-budget optimum is discretely concave are precisely the positive multiples of lcm(1,...,L). The statement uses an optimizer-free equivalent: for each pair of feasible endpoint allocations at distance 2q there is an allocation at the middle budget worth at least their average.
-- source:
--   P06, independent chains, 12 December 2026, 18:32 and 18:42 UTC.

import Definitions.hex_82.hex_31.Def_P06ChainsResult

theorem P06ChainsTheorem : ∀ L : ℕ, 1 ≤ L →
    (∀ q, ChainStride.Universal L q ↔ 0 < q ∧ ChainStride.period L ∣ q) ∧
    IsLeast {q | ChainStride.Universal L q} (ChainStride.period L) := by sorry
