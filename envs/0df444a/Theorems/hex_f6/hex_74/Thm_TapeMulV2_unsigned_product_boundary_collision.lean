-- Prove2me | Theorems.hex_f6.hex_74.Thm_TapeMulV2_unsigned_product_boundary_collision
-- name    : TapeMulV2.unsigned_product_boundary_collision
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:57:12.104559+00:00
-- url     : https://prove2.me/theorems/f6745fe7-a57e-5b41-8b93-aba64adecab5
-- title:
--   Unsigned product boundary collision (ARR-2026-6W84HHWBAA927T02)
-- statement:
--   Formalized theorem `TapeMulV2.unsigned_product_boundary_collision` from **Constructive Dyadic Walsh-Hadamard Factorization, Arbitrary-k Mersenne-CRT Arithmetic, Exact Integer Newton Convergence, and Non-Asymptotic Tape-Barrier Certificates in Lean 4** (`ARR-2026-6W84HHWBAA927T02`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/TapeMultiplicationV2.lean` (`ARR-2026-6W84HHWBAA927T02`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Dyadic Walsh-Hadamard Factorization, Arbitrary-k Mersenne-CRT Arithmetic, Exact Integer Newton Convergence, and Non-Asymptotic Tape-Barrier Certifi", AIRR.SCIENCE record ARR-2026-6W84HHWBAA927T02, https://airr.science/papers/ARR-2026-6W84HHWBAA927T02/ (DOI: 10.5281/zenodo.24652392) — src/lean/TapeMultiplicationV2.lean#L965-L978

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem TapeMulV2.unsigned_product_boundary_collision (n : Nat) (hn : 1 ≤ n) :
    let M := (2 ^ n - 1) ^ 2
    let a := 2 ^ n - 1
    a < 2 ^ n ∧ 0 < M ∧ (a * a) % M = 0 % M ∧ a * a ≠ 0 := by sorry
