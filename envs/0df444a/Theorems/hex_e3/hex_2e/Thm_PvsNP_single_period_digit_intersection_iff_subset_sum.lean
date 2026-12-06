-- Prove2me | Theorems.hex_e3.hex_2e.Thm_PvsNP_single_period_digit_intersection_iff_subset_sum
-- name    : PvsNP.single_period_digit_intersection_iff_subset_sum
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T17:16:23.68019+00:00
-- url     : https://prove2.me/theorems/e32e462e-8881-50b2-9650-88e18eb3badf
-- title:
--   Digit choices and one modular progression characterize an exact subset sum
-- statement:
--   Each digit independently chooses zero or its associated item weight. Assume the sum of all weights and the target are smaller than m. Some resulting base-m-plus-one word lies in the residue class of the target modulo m exactly when a subset of weights has the target sum.
-- source:
--   Base expansion and exact subset sum in a single modular progression.

import Mathlib

theorem PvsNP.single_period_digit_intersection_iff_subset_sum (weights : List ℕ) (m target : ℕ) (sum_small : weights.sum < m) (target_small : target < m) :
    let chooses := List.Forall₂ (fun weight digit : ℕ => digit = 0 ∨ digit = weight) weights
    let value := fun d : List ℕ => d.foldr (fun x r => x + (m + 1) * r) 0
    (∃ d : List ℕ, chooses d ∧ value d < (m + 1) ^ weights.length ∧ value d % m = target) ↔
      (∃ d : List ℕ, chooses d ∧ d.sum = target) := by sorry
