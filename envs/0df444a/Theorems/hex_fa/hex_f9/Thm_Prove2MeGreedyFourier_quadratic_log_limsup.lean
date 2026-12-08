-- Prove2me | Theorems.hex_fa.hex_f9.Thm_Prove2MeGreedyFourier_quadratic_log_limsup
-- name    : Prove2MeGreedyFourier.quadratic_log_limsup
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T03:52:16.951895+00:00
-- url     : https://prove2.me/theorems/faf9e3a1-3809-5abf-8162-d576cd9e641b
-- title:
--   The exact squared-logarithmic Fourier limsup
-- statement:
--   For any sequence starting at one circle point and thereafter choosing an energy minimizer, the limsup of the weighted Fourier sum divided by the square of the natural logarithm of the sample size equals 1/(6 log 2). [Archived original source](https://web.archive.org/web/20250520163530id_/https://faculty.washington.edu/steinerb/openproblems.pdf#page=25) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/steinerberger-greedy-fourier/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/steinerberger-greedy-fourier/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/SteinerbergerGreedy.lean)
-- source:
--   Stefan Steinerberger, Some Open Problems, §20 in the March 31, 2026 revision and §23, p. 25 in the archived January 6, 2025 revision, https://web.archive.org/web/20250520163530id_/https://faculty.washington.edu/steinerb/openproblems.pdf#page=25

import Definitions.hex_41.hex_56.Def_Prove2MeGreedyFourier

open Prove2MeGreedyFourier

open scoped BigOperators

theorem Prove2MeGreedyFourier.quadratic_log_limsup (x : ℕ → ℝ) (hx : Greedy x) :
    Filter.limsup (fun n : ℕ => weightedSum x n / (Real.log (n : ℝ))^2)
      Filter.atTop = 1/(6*Real.log 2) := by sorry
