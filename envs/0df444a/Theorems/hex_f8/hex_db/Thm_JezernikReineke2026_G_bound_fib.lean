-- Prove2me | Theorems.hex_f8.hex_db.Thm_JezernikReineke2026_G_bound_fib
-- name    : JezernikReineke2026.G_bound_fib
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:02:53.441366+00:00
-- url     : https://prove2.me/theorems/f8db3d3a-011b-52cb-8f46-20d238989e9f
-- title:
--   Proposition 3.12 proof: G <= 1 - delta d along Fibonacci dimensions
-- statement:
--   With d = F_{2j}, r = F_{2j-2}: there are delta > 0 and J such that for all j >= J and all real u, w with 1 <= w, 1 <= d - r - w and d - 3(d - r - w) <= u: G = -u^2 + w(3u - w - 2r) <= 1 - delta d.
-- source:
--   U. Jezernik and M. Reineke, Optimality of finite field dimension expanders, arXiv:2610.32394 (2026), Section 3.4, proof of Proposition 3.12

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib

namespace JezernikReineke2026

open Module Filter Topology

theorem G_bound_fib : ∃ δ : ℝ, 0 < δ ∧ ∃ J : ℕ, ∀ j ≥ J, ∀ u w : ℝ, 1 ≤ w →
    1 ≤ (Nat.fib (2 * j) : ℝ) - Nat.fib (2 * j - 2) - w →
    (Nat.fib (2 * j) : ℝ) - 3 * ((Nat.fib (2 * j) : ℝ) - Nat.fib (2 * j - 2) - w) ≤ u →
    -u ^ 2 + w * (3 * u - w - 2 * Nat.fib (2 * j - 2)) ≤ 1 - δ * Nat.fib (2 * j) := by
  sorry

end JezernikReineke2026
