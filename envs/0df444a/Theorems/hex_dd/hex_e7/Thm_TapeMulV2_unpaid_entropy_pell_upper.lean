-- Prove2me | Theorems.hex_dd.hex_e7.Thm_TapeMulV2_unpaid_entropy_pell_upper
-- name    : TapeMulV2.unpaid_entropy_pell_upper
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:59:25.515249+00:00
-- url     : https://prove2.me/theorems/dde75a94-7697-5fbc-9ee3-f546b23121d2
-- title:
--   Unpaid entropy pell upper: Theorem 4.1(b): Arbitrarily sharp cleared-integer UPPER thresholds for unpaid entropy
-- statement:
--   Theorem 4.1(b): Arbitrarily sharp cleared-integer UPPER thresholds for unpaid entropy
--       (odd j = 2k + 1): 2(q - p)^2 > q^2  ==>  P_{2k+1} * p < (P_{2k+1} - Q_{2k+1}) * q.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TapeMulV2.unpaid_entropy_pell_upper` from `src/lean/TapeMultiplicationV2.lean` (`ARR-2026-6W84HHWBAA927T02`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Dyadic Walsh-Hadamard Factorization, Arbitrary-k Mersenne-CRT Arithmetic, Exact Integer Newton Convergence, and Non-Asymptotic Tape-Barrier Certifi", AIRR.SCIENCE record ARR-2026-6W84HHWBAA927T02, https://airr.science/papers/ARR-2026-6W84HHWBAA927T02/ (DOI: 10.5281/zenodo.24652392) — src/lean/TapeMultiplicationV2.lean#L1340-L1381

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem TapeMulV2.unpaid_entropy_pell_upper (k p q : Nat) (hpq : p < q)
    (hbar : 2 * (q - p) * (q - p) > q * q) :
    (pellPair (2 * k + 1)).1 * p < ((pellPair (2 * k + 1)).1 - (pellPair (2 * k + 1)).2) * q := by sorry
