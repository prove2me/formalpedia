-- Prove2me | Theorems.hex_e9.hex_fd.Thm_ShiftedSemigroupCore_zero_sum_quadratic_cutoff
-- name    : ShiftedSemigroupCore.zero_sum_quadratic_cutoff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T07:12:17.913233+00:00
-- url     : https://prove2.me/theorems/e9fd2064-a5e2-5ec9-9b9e-dd4dc6f6bd91
-- title:
--   Zero sum quadratic cutoff: **Theorem 2.1(a) (Quadratic Stabilization Cutoff):**
-- statement:
--   **Theorem 2.1(a) (Quadratic Stabilization Cutoff):**
--       For any $c \ge 3$ and $x \ge (c - 2)(c - 1) = c^2 - 3c + 2$,
--       $(c - 1)^2 < x + c$, forcing every minimal representation of $x + c$ to use $c$.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ShiftedSemigroupCore.zero_sum_quadratic_cutoff` from `src/lean/ShiftedSemigroupCore.lean` (`ARR-2026-5G15HR2KWY9RP8T2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Asymptotic Cohen-Macaulay Type Explosion, Sharp Four-Generator Bounds, and Base-d Hypercube Monomial Curves for Shifted Numerical Semigroups", AIRR.SCIENCE record ARR-2026-5G15HR2KWY9RP8T2, https://airr.science/papers/ARR-2026-5G15HR2KWY9RP8T2/ (DOI: 10.5281/zenodo.24641636) — src/lean/ShiftedSemigroupCore.lean#L428-L438

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore

theorem ShiftedSemigroupCore.zero_sum_quadratic_cutoff (c x : Nat) (hc : 3 ≤ c)
    (hx : (c - 2) * (c - 1) ≤ x) : (c - 1) * (c - 1) < x + c := by sorry
