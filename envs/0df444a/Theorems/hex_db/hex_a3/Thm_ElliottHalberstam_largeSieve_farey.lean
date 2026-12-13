-- Prove2me | Theorems.hex_db.hex_a3.Thm_ElliottHalberstam_largeSieve_farey
-- name    : ElliottHalberstam.largeSieve_farey
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:35:09.60135+00:00
-- url     : https://prove2.me/theorems/dba36de8-2be1-5844-bc34-a6639168b4b6
-- title:
--   The additive large sieve at the Farey fractions
-- statement:
--   For $Q \ge 1$, $M \in \mathbb{R}$, $N \in \mathbb{N}$ and complex $a_0, \dots, a_{N-1}$,
--   $$\sum_{q=1}^{Q}\ \sum_{\substack{0 \le b < q\\ (b,q)=1}} \Big|\sum_{n=0}^{N-1} a_n\, e\Big(-(M+n)\frac{b}{q}\Big)\Big|^2 \le (4N + 5Q^2 + 4)\sum_{n=0}^{N-1} |a_n|^2,$$
--   where $e(x) = e^{2\pi i x}$.
--
--   _Role:_ the additive large sieve, converted to characters via Gauss sums.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/LargeSieveCharacters.lean#L86-L97

import Mathlib
import Definitions.hex_fc.hex_10.Def_EH_LargeSieveCharacters

open Finset
open ElliottHalberstam

theorem ElliottHalberstam.largeSieve_farey {Q : ℕ} (hQ : 1 ≤ Q) (M : ℝ) (N : ℕ) (a : ℕ → ℂ) :
    ∑ q ∈ Icc 1 Q, ∑ b ∈ range q with Nat.Coprime b q,
        ‖∑ n ∈ range N, a n * eC ((M + n) * (-(b : ℝ) / q))‖ ^ 2 ≤
      (4 * N + 5 * (Q : ℝ) ^ 2 + 4) * ∑ n ∈ range N, ‖a n‖ ^ 2 := by sorry
