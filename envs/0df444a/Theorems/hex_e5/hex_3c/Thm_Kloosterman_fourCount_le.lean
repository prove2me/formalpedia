-- Prove2me | Theorems.hex_e5.hex_3c.Thm_Kloosterman_fourCount_le
-- name    : Kloosterman.fourCount_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:18:55.849979+00:00
-- url     : https://prove2.me/theorems/e53ce11a-df3e-5468-969a-f4e9a51b72bc
-- title:
--   For a prime p, the solutions counted by N(p) have {y₁, y₂} = {x₁, x₂} or x₁ + x₂ = y₁ + y₂ = 0, so N(p) ≤ 3 (p − 1)²
-- statement:
--   For a prime `p`, the solutions counted by `N(p)` have `{y₁, y₂} = {x₁, x₂}` or `x₁ + x₂ = y₁ + y₂ = 0`, so `N(p) ≤ 3 (p − 1)²`.
--
--   _Role:_ part of a Lean development of Kloosterman sums K(a, b; q) = Σ_{x ∈ (ℤ/q)ˣ} e((ax + bx⁻¹)/q): elementary properties, the second and fourth moments, and Kloosterman's 1926 bound |K(a, b; p)| ≤ 2p^{3/4} (Weil's bound 2√p is not proved). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Kloosterman/Kloosterman/Moments.lean#L133-L192

import Mathlib
import Definitions.hex_d1.hex_96.Def_KL_Moments

open Finset
open Kloosterman
variable {q : ℕ} [NeZero q]
variable {p : ℕ} [Fact p.Prime]

theorem Kloosterman.fourCount_le : fourCount p ≤ 3 * (p - 1) ^ 2 := by sorry
