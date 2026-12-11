-- Prove2me | Theorems.hex_ef.hex_66.Thm_TapeMulV2_unsigned_product_range_sharp
-- name    : TapeMulV2.unsigned_product_range_sharp
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:57:03.766879+00:00
-- url     : https://prove2.me/theorems/ef667db7-33c0-5eb8-a00c-c76f97e050e0
-- title:
--   Unsigned product range sharp: Theorem 2.3 (Sharp Unsigned & Balanced-Signed Product Dynamic-Range Dichotomy)
-- statement:
--   Theorem 2.3 (Sharp Unsigned & Balanced-Signed Product Dynamic-Range Dichotomy).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TapeMulV2.unsigned_product_range_sharp` from `src/lean/TapeMultiplicationV2.lean` (`ARR-2026-6W84HHWBAA927T02`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Dyadic Walsh-Hadamard Factorization, Arbitrary-k Mersenne-CRT Arithmetic, Exact Integer Newton Convergence, and Non-Asymptotic Tape-Barrier Certifi", AIRR.SCIENCE record ARR-2026-6W84HHWBAA927T02, https://airr.science/papers/ARR-2026-6W84HHWBAA927T02/ (DOI: 10.5281/zenodo.24652392) — src/lean/TapeMultiplicationV2.lean#L955-L963

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem TapeMulV2.unsigned_product_range_sharp (n a b M : Nat)
    (ha : a < 2 ^ n) (hb : b < 2 ^ n) (hM : (2 ^ n - 1) ^ 2 < M) :
    a * b < M := by sorry
