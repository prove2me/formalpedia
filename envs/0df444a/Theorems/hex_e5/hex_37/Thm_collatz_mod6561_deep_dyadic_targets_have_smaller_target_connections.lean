-- Prove2me | Theorems.hex_e5.hex_37.Thm_collatz_mod6561_deep_dyadic_targets_have_smaller_target_connections
-- name    : collatz_mod6561_deep_dyadic_targets_have_smaller_target_connections
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T20:11:00.250725+00:00
-- url     : https://prove2.me/theorems/e537c0c1-230a-5019-be97-94a243b807dc
-- title:
--   Smaller-target connections for deep dyadic Collatz inputs in the 29 classes
-- statement:
--   A positive input $n$ in one of the 29 classes modulo $6561$ has a strictly smaller connected input in the same set whenever $2^{486}$ divides $n$ or $2^{1189}$ divides $3n+1$.
-- source:
--   Dyadic smaller-target connections for the residual at https://prove2.me/theorems/eb3c65e7-a4dd-57f0-be5f-4b184ee51db7.

import Definitions.hex_98.hex_5d.Def_collatzStepMap
import Mathlib.Data.Nat.ModEq
import Mathlib.Logic.Function.Iterate

theorem collatz_mod6561_deep_dyadic_targets_have_smaller_target_connections (n : ℕ) (hn : 0 < n)
    (hclass : n%6561 ∈ ([182, 263, 506, 668, 911, 992, 1154, 1640, 2180, 2369, 2450, 2693, 2855, 3098, 3179, 3584, 3827, 4070, 4313, 4556, 5042, 5285, 5366, 5528, 5609, 6014, 6095, 6500, 6554] : List ℕ))
    (hdiv : (2:ℕ)^486 ∣ n ∨ (2:ℕ)^1189 ∣ 3*n+1) :
    ∃ k a b : ℕ, 0 < k ∧ k < n ∧ k%6561 ∈ ([182, 263, 506, 668, 911, 992, 1154, 1640, 2180, 2369, 2450, 2693, 2855, 3098, 3179, 3584, 3827, 4070, 4313, 4556, 5042, 5285, 5366, 5528, 5609, 6014, 6095, 6500, 6554] : List ℕ) ∧
      collatzStep^[a] n = collatzStep^[b] k := by sorry
