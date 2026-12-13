-- Prove2me | Theorems.hex_f4.hex_d9.Thm_ElliottHalberstam_sum_trivial_le
-- name    : ElliottHalberstam.sum_trivial_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:51:17.324655+00:00
-- url     : https://prove2.me/theorems/f4d98338-1918-5936-bfd9-fd1acf5ebaaa
-- title:
--   The trivial bounds summed over q ≤ Q
-- statement:
--   Let $n, N, Q \in \mathbb{N}$ with $N \ge 1$, $Q \le N + 1$, and $0 \le c \le 2 + \log N$. Then
--   $$\sum_{q=1}^{Q}\Big(c\Big(\frac nq + 1\Big) + \frac{2n}{\varphi(q)}\Big) \le 5\,(2 + \log N)^3\,(n + Q).$$
--
--   _Role:_ the common form of the trivial bounds used in the transfer between the $\pi$ and $\vartheta$ forms.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/Equivalence.lean#L119-L173

import Mathlib
import Definitions.hex_d8.hex_18.Def_EH_PartialSummation

open Finset Real ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.sum_trivial_le {n N Q : ℕ} (hN : 1 ≤ N) (hQ : Q ≤ N + 1) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : c ≤ 2 + Real.log N) :
    ∑ q ∈ Icc 1 Q, (c * ((n : ℝ) / q + 1) + 2 * n * ((q.totient : ℝ))⁻¹) ≤
      5 * (2 + Real.log N) ^ 3 * (n + Q) := by sorry
