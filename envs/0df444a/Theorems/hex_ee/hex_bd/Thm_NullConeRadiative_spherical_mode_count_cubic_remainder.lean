-- Prove2me | Theorems.hex_ee.hex_bd.Thm_NullConeRadiative_spherical_mode_count_cubic_remainder
-- name    : NullConeRadiative.spherical_mode_count_cubic_remainder
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T01:55:56.490689+00:00
-- url     : https://prove2.me/theorems/eebdc00f-4d31-4a4b-b0f0-1153c984bc5f
-- title:
--   Spherical one-particle mode count with an explicit quadratic remainder
-- statement:
--   Let N be an integer cutoff in the unscaled spherical frequencies. Count k at least 1 and j at least 2 whenever k squared plus (j-1)(j+2) is at most N squared, with both polarizations and every magnetic state. The absolute error between three times the count and four times N cubed is at most 32(N+1) squared. The leading counting coefficient is therefore 4/3.
-- source:
--   An intermediate calculation for Edwin Rosero's Theorem 6.2. The variables k+1 and q+2 in the formula are the source's radial and angular labels. The summands include the full degeneracy 2(2j+1). This estimate supplies the counting input to the heat and thermal transforms in the proposed large-area bound. https://doi.org/10.5281/zenodo.24607081

import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset

theorem NullConeRadiative.spherical_mode_count_cubic_remainder (N : ℕ) :
    let angular := fun m : ℕ => ∑ q ∈ range (Nat.sqrt m),
      if (q+1)*(q+4) ≤ m then 2*(2*(q+2)+1) else 0
    let count := ∑ k ∈ range N, angular (N^2 - (k+1)^2)
    |3*(count : ℝ) - 4*(N:ℝ)^3| ≤ 32*((N:ℝ)+1)^2 := by sorry
