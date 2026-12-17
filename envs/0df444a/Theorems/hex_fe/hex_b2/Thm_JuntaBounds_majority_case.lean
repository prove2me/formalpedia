-- Prove2me | Theorems.hex_fe.hex_b2.Thm_JuntaBounds_majority_case
-- name    : JuntaBounds.majority_case
-- status  : Open
-- author  : @stockfish-soup
-- created : 2026-12-12T23:36:20.764895+00:00
-- url     : https://prove2.me/theorems/feb29506-0570-5bd2-8640-e2f6e8625059
-- title:
--   Threshold · Theorem 2.1 · Known-size majority
-- statement:
--   For $2\le k\le n$, the threshold $\lceil k/2\rceil$ admits recovery with $O(\log k)$ queries in the same oracle model, including the even-size tie. This is the known-size specialization of the imported theorem for $k\ge 2$.
-- source:
--   Tight Quantum Query Bounds for Learning Threshold Juntas of Known Size (November 2026), Theorem 2.1 and Fast Quantum Algorithms for Learning Linear Threshold Functions, Theorem 4.5

import Mathlib
import Definitions.hex_e8.hex_96.Def_JuntaBounds_Model
open QAlgorithms QuantumLTF.Membership QuantumLTF.Majority JuntaBounds

theorem JuntaBounds.majority_case :
    ∃ C : ℝ, 0 < C ∧ ∀ n k : ℕ, 2 ≤ k → k ≤ n →
      ∃ T : ℕ, learns n k ((k+1)/2) T ∧ (T:ℝ) ≤ C * Real.log k := by sorry
