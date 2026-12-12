-- Prove2me | Theorems.hex_de.hex_ed.Thm_IntervalOrderBalance_log_concave_second_moment
-- name    : IntervalOrderBalance.log_concave_second_moment
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:19:46.756003+00:00
-- url     : https://prove2.me/theorems/deedeaa1-3273-5cd4-ab46-20585d29536d
-- title:
--   Log concave second moment: Theorem 2(a) (Universal Log-Concave Second-Moment Inequality):
-- statement:
--   Theorem 2(a) (Universal Log-Concave Second-Moment Inequality):
--       For EVERY finite sequence f : Nat -> Nat that is positive and log-concave on [0, N)
--       (covering arbitrary finite strictly-decreasing Nat sequences!),
--         f(0) * S_N(f) <= P_N(f)^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `IntervalOrderBalance.log_concave_second_moment` from `src/lean/IntervalOrderBalanceCore.lean` (`ARR-2026-1B1SVPK1E49TT8J0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Nested-Pair Balance Laws, Single-Separator Bijections, and Unconditional 1/3-2/3 Resolution for Bounded-Magnitude and Sparse-Middle Height-3 Interval Orde", AIRR.SCIENCE record ARR-2026-1B1SVPK1E49TT8J0, https://airr.science/papers/ARR-2026-1B1SVPK1E49TT8J0/ (DOI: 10.5281/zenodo.24649797) — src/lean/IntervalOrderBalanceCore.lean#L226-L257

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0

open IntervalOrderBalance

theorem IntervalOrderBalance.log_concave_second_moment (f : Nat → Nat) (N : Nat)
    (hpos : ∀ k, k < N → 0 < f k)
    (hlc : ∀ k, k + 2 < N → f k * f (k + 2) ≤ f (k + 1) * f (k + 1)) :
    f 0 * partialMoment f N ≤ partialSum f N * partialSum f N := by sorry
