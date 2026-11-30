-- Prove2me | Theorems.hex_fc.hex_94.Thm_GRH_nonprincipal_signed_prime_prefix_stretched_exponential_saving
-- name    : GRH.nonprincipal_signed_prime_prefix_stretched_exponential_saving
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T03:53:51.31305+00:00
-- url     : https://prove2.me/theorems/fc9428d1-f46c-5413-899c-bb63d2c1be5b
-- title:
--   Stretched exponential cancellation in fixed-character prime prefixes
-- statement:
--   For each fixed nonprincipal Dirichlet character, the real log-weighted prime prefix up to n has absolute value at most D n exp(-a sqrt(log n)) for all sufficiently large n, for some positive a and nonnegative D.
-- source:
--   Strengthens https://prove2.me/theorems/d51e0ecd-45a7-4a73-9e98-b2d998ebf20a for the finite GRH windows. Uses https://prove2.me/theorems/49f1274c-362f-4657-98b2-44f7ce4ae50e.

import Mathlib
open Finset Filter ArithmeticFunction
open scoped Topology

theorem GRH.nonprincipal_signed_prime_prefix_stretched_exponential_saving (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∃ a D : ℝ, 0 < a ∧ 0 ≤ D ∧ ∀ᶠ n : ℕ in atTop,
      |∑ i ∈ range (n+1), (if i.Prime then Real.log i else 0)*(χ (i:ZMod q)).re| ≤
        D*(n:ℝ)*Real.exp (-a*Real.sqrt (Real.log n)) := by sorry
