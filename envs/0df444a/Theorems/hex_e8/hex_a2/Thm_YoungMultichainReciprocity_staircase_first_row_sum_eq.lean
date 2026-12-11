-- Prove2me | Theorems.hex_e8.hex_a2.Thm_YoungMultichainReciprocity_staircase_first_row_sum_eq
-- name    : YoungMultichainReciprocity.staircase_first_row_sum_eq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T19:42:16.377414+00:00
-- url     : https://prove2.me/theorems/e8a20f3c-71ab-533b-9b45-e2cd9a6aede9
-- title:
--   Staircase first row sum eq: Theorem 2.2 (Exact Universal Reciprocity Exponent D(k, m) = k*(2m + k - 1)/2, ALL m, k >= 1):
-- statement:
--   Theorem 2.2 (Exact Universal Reciprocity Exponent D(k, m) = k*(2m + k - 1)/2, ALL m, k >= 1):
--       2 * sum_{j=0}^{k-1} staircaseShift(m, k, 0, j) = k * (2*m + k - 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YoungMultichainReciprocity.staircase_first_row_sum_eq` from `lean/YoungMultichainReciprocitySharp.lean` (`ARR-2026-5FS49E2Y3J95XA84`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Kreweras-LGV Determinantal Laplace Formula, Universal Staircase-Shift Reciprocity, Closed-Form Second-Order Asymptotics, and Exact k = 2 Parity-Pole Cancellatio", AIRR.SCIENCE record ARR-2026-5FS49E2Y3J95XA84, https://airr.science/papers/ARR-2026-5FS49E2Y3J95XA84/ (DOI: 10.5281/zenodo.24731685) — lean/YoungMultichainReciprocitySharp.lean#L293-L320

import Definitions.hex_d5.hex_85.Def_YoungMultichainReciprocitySharp_95XA84

open YoungMultichainReciprocity

theorem YoungMultichainReciprocity.staircase_first_row_sum_eq (m k : Nat) (hm : 1 ≤ m) :
    2 * firstRowShiftSum m k k = k * (2 * m + k - 1) := by sorry
