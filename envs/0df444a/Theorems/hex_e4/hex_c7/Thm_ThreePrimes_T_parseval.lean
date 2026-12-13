-- Prove2me | Theorems.hex_e4.hex_c7.Thm_ThreePrimes_T_parseval
-- name    : ThreePrimes.T_parseval
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:16:16.169224+00:00
-- url     : https://prove2.me/theorems/e4c7bfa0-3a46-5255-8750-91585a28207f
-- title:
--   Parseval for T(N, β)
-- statement:
--   With $T(N, \beta) = \sum_{1 \le n \le N} e(n\beta)$, if $M > N$ then for every $\theta$, $\sum_{0 \le j < M} |T(N, j/M - \theta)|^2 = MN$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/CircleShift.lean#L96-L138

import Mathlib
import Definitions.hex_68.hex_6b.Def_TP_ThreePrimes_CircleShift

open Finset ArithmeticFunction ElliottHalberstam
open ThreePrimes

theorem ThreePrimes.T_parseval {N M : ℕ} (hM : N < M) (θ : ℝ) :
    ∑ j ∈ range M, ‖T N (j / M - θ)‖ ^ 2 = M * N := by sorry
