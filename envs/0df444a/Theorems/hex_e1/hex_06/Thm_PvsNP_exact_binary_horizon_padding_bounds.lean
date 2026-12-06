-- Prove2me | Theorems.hex_e1.hex_06.Thm_PvsNP_exact_binary_horizon_padding_bounds
-- name    : PvsNP.exact_binary_horizon_padding_bounds
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T23:31:18.498076+00:00
-- url     : https://prove2.me/theorems/e106cb58-5acc-5e01-b14b-6706700340b2
-- title:
--   Two-sided padding bounds for an exact binary time horizon
-- statement:
--   For a nonnegative integer horizon T, let L be the integer binary logarithm of T+2. Choose padding size 2^(floor(sqrt(L))+1). A total input length n with n+2 at least this size guarantees T ≤ (n+2)^floor(log₂(n+2)). Conversely, if this clock covers T, then the chosen padding size is at most 2(n+2).
--
--   These bounds compare a binary-supplied horizon with the input length required by an exact native quasi-time clock.
-- source:
--   Exact simulation at a supplied binary horizon, section Uniform padding in both directions, recorded-diagonal-exact-binary-horizon.md.

import Mathlib

set_option autoImplicit false

theorem PvsNP.exact_binary_horizon_padding_bounds (horizon length : ℕ) :
    let pad := 2 ^ ((horizon + 2).log2.sqrt + 1)
    let clock := (length + 2) ^ (length + 2).log2
    (pad ≤ length + 2 → horizon ≤ clock) ∧
      (horizon ≤ clock → pad ≤ 2 * (length + 2)) := by sorry
