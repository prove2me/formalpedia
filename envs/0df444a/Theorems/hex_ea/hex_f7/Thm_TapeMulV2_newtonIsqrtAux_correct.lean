-- Prove2me | Theorems.hex_ea.hex_f7.Thm_TapeMulV2_newtonIsqrtAux_correct
-- name    : TapeMulV2.newtonIsqrtAux_correct
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:59:48.92056+00:00
-- url     : https://prove2.me/theorems/eaf75f96-51fb-5959-8e08-07af338ec2a5
-- title:
--   Newton Isqrt Aux correct: Theorem 3.2 (Total Correctness of Integer Newton isqrt):
-- statement:
--   Theorem 3.2 (Total Correctness of Integer Newton isqrt):
--       For EVERY N >= 1 and EVERY initial guess s0 >= 1 with N < (s0 + 1)^2,
--       newtonIsqrtAux N s0 returns the EXACT integer square root r with r^2 <= N < (r+1)^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TapeMulV2.newtonIsqrtAux_correct` from `src/lean/TapeMultiplicationV2.lean` (`ARR-2026-6W84HHWBAA927T02`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Dyadic Walsh-Hadamard Factorization, Arbitrary-k Mersenne-CRT Arithmetic, Exact Integer Newton Convergence, and Non-Asymptotic Tape-Barrier Certifi", AIRR.SCIENCE record ARR-2026-6W84HHWBAA927T02, https://airr.science/papers/ARR-2026-6W84HHWBAA927T02/ (DOI: 10.5281/zenodo.24652392) — src/lean/TapeMultiplicationV2.lean#L1133-L1159

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem TapeMulV2.newtonIsqrtAux_correct (N s : Nat) (hN : 1 ≤ N) (hs : 0 < s)
    (hupper : ∀ r : Nat, r * r ≤ N → r ≤ s) :
    let r := newtonIsqrtAux N s
    r * r ≤ N ∧ N < (r + 1) * (r + 1) := by sorry
