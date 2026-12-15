-- Prove2me | Theorems.hex_e1.hex_ff.Thm_Kloosterman_totient_mul_norm_pow_four_le
-- name    : Kloosterman.totient_mul_norm_pow_four_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:18:49.353394+00:00
-- url     : https://prove2.me/theorems/e1ff3077-1bd9-537b-bb2d-b66c160d530c
-- title:
--   If a is a unit then φ(q) |K(a, b; q)|⁴ ≤ q² N(q)
-- statement:
--   If `a` is a unit then `φ(q) |K(a, b; q)|⁴ ≤ q² N(q)`: the `φ(q)` pairs `(a u, b u⁻¹)` all have the same Kloosterman sum.
--
--   _Role:_ part of a Lean development of Kloosterman sums K(a, b; q) = Σ_{x ∈ (ℤ/q)ˣ} e((ax + bx⁻¹)/q): elementary properties, the second and fourth moments, and Kloosterman's 1926 bound |K(a, b; p)| ≤ 2p^{3/4} (Weil's bound 2√p is not proved). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Kloosterman/Kloosterman/Moments.lean#L107-L127

import Mathlib
import Definitions.hex_d1.hex_96.Def_KL_Moments

open Finset
open Kloosterman
variable {q : ℕ} [NeZero q]

theorem Kloosterman.totient_mul_norm_pow_four_le (a : (ZMod q)ˣ) (b : ZMod q) :
    (q.totient : ℝ) * ‖kloosterman (a : ZMod q) b‖ ^ 4 ≤ (q : ℝ) ^ 2 * fourCount q := by sorry
