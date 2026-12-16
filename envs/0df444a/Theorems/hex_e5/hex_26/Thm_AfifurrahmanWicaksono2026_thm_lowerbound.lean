-- Prove2me | Theorems.hex_e5.hex_26.Thm_AfifurrahmanWicaksono2026_thm_lowerbound
-- name    : AfifurrahmanWicaksono2026.thm_lowerbound
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:15:02.692024+00:00
-- url     : https://prove2.me/theorems/e5265faa-3373-5005-bc48-e62f49ec66fe
-- title:
--   Theorem 1.4: lower bound for N_n(H)
-- statement:
--   For n >= 2 there is c > 0 with N_n(H) >= c H^{n^2 - 2n + 2} log H for all large H.
-- source:
--   M. Afifurrahman and W. B. Wicaksono, Statistics of nondiagonalizable integer matrices, arXiv:2612.19925 (2026), Theorem 1.4

import Definitions.hex_ce.hex_13.Def_AfifurrahmanWicaksono2026_Defs
import Mathlib

namespace AfifurrahmanWicaksono2026

open Polynomial

theorem thm_lowerbound (n : ℕ) (hn : 2 ≤ n) :
    ∃ c : ℝ, 0 < c ∧ ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H →
      c * (H : ℝ) ^ (n ^ 2 - 2 * n + 2) * Real.log H ≤ (N n H : ℝ) := by
  sorry

end AfifurrahmanWicaksono2026
