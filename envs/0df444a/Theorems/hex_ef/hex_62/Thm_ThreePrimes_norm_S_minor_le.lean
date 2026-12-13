-- Prove2me | Theorems.hex_ef.hex_62.Thm_ThreePrimes_norm_S_minor_le
-- name    : ThreePrimes.norm_S_minor_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:18:01.383733+00:00
-- url     : https://prove2.me/theorems/ef62c39e-578f-5040-a022-6f3640d6ed8d
-- title:
--   S(N, α) on the minor arcs
-- statement:
--   Let $\mathcal I_P = \{(q, a) : 1 \le q \le P,\ 0 \le a < q,\ (a, q) = 1\}$ (`arcIdx`). For $M, N, L$, the major arc around $a/q$ is $\mathfrak M(q, a) = \{0 \le j < M : \|j/M - a/q\| \le L/N\}$ (`arc`), and the minor arcs $\mathfrak m$ are the $j < M$ in no major arc (`minor`). Take $L = P^3$. If $P \ge 2$, $2P^5 < N$ and $j \in \mathfrak m$, then with $S(N, \alpha) = \sum_{1 \le n \le N} \Lambda(n) e(n\alpha)$,
--   $$|S(N, j/M)| \le \frac{173\,(1 + \log 2N)^3\,N}{\sqrt P}.$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/Conditional.lean#L102-L232

import Mathlib
import Definitions.hex_80.hex_f8.Def_TP_ThreePrimes_Assembly
import Definitions.hex_c5.hex_56.Def_TP_ThreePrimes_PsiBounds
import Definitions.hex_94.hex_fc.Def_TP_ThreePrimes_Reduction

open Finset ArithmeticFunction ElliottHalberstam Filter
open scoped ArithmeticFunction.Moebius Classical
open ThreePrimes

theorem ThreePrimes.norm_S_minor_le {M N P j : ℕ} (hP : 2 ≤ P) (hPN : 2 * P ^ 5 < N)
    (hj : j ∈ minor M N (P ^ 3) P) :
    ‖S N (j / M)‖ ≤ 173 * (1 + Real.log (2 * N)) ^ 3 * N / Real.sqrt P := by sorry
