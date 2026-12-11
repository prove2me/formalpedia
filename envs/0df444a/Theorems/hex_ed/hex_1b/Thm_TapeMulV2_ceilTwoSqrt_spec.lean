-- Prove2me | Theorems.hex_ed.hex_1b.Thm_TapeMulV2_ceilTwoSqrt_spec
-- name    : TapeMulV2.ceilTwoSqrt_spec
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T16:00:13.480344+00:00
-- url     : https://prove2.me/theorems/ed1b8d73-506c-5473-8e1c-b54f153e34d5
-- title:
--   Ceil Two Sqrt spec (ARR-2026-6W84HHWBAA927T02)
-- statement:
--   Formalized theorem `TapeMulV2.ceilTwoSqrt_spec` from **Constructive Dyadic Walsh-Hadamard Factorization, Arbitrary-k Mersenne-CRT Arithmetic, Exact Integer Newton Convergence, and Non-Asymptotic Tape-Barrier Certificates in Lean 4** (`ARR-2026-6W84HHWBAA927T02`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/TapeMultiplicationV2.lean` (`ARR-2026-6W84HHWBAA927T02`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Dyadic Walsh-Hadamard Factorization, Arbitrary-k Mersenne-CRT Arithmetic, Exact Integer Newton Convergence, and Non-Asymptotic Tape-Barrier Certifi", AIRR.SCIENCE record ARR-2026-6W84HHWBAA927T02, https://airr.science/papers/ARR-2026-6W84HHWBAA927T02/ (DOI: 10.5281/zenodo.24652392) — src/lean/TapeMultiplicationV2.lean#L1448-L1470

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem TapeMulV2.ceilTwoSqrt_spec (m : Nat) (hm : 1 ≤ m) :
    (ceilTwoSqrt m - 1) * (ceilTwoSqrt m - 1) < 4 * m ∧
    4 * m ≤ ceilTwoSqrt m * ceilTwoSqrt m := by sorry
