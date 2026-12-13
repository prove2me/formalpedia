-- Prove2me | Theorems.hex_fc.hex_d7.Thm_ElliottHalberstam_sum_term_eq_strip
-- name    : ElliottHalberstam.sum_term_eq_strip
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:58:54.443082+00:00
-- url     : https://prove2.me/theorems/fcd766b0-15b8-5a75-9250-4dce82635b6b
-- title:
--   Partial summation for a periodic Dirichlet series
-- statement:
--   Let $\Phi : \mathbb{Z}/q \to \mathbb{C}$, $s \in \mathbb{C}$ and $N \in \mathbb{N}$. Then
--   $$\sum_{n=1}^{N}\Phi(n)\,n^{-s} = S(N)\,(N+1)^{-s} + \sum_{k=1}^{N} S(k)\big(k^{-s} - (k+1)^{-s}\big),$$
--   where $S(n) = \sum_{m=1}^{n}\Phi(m)$ is the partial sum of the periodic coefficients (`periodicSum`).
--
--   _Role:_ the summation by parts that continues periodic Dirichlet series to $\operatorname{Re} s > 0$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/LFunctionStrip.lean#L123-L140

import Mathlib
import Definitions.hex_64.hex_4b.Def_EH_LFunctionStrip

open Finset Filter Topology
open ElliottHalberstam
variable {q : ℕ} [NeZero q]
omit [NeZero q] in

theorem ElliottHalberstam.sum_term_eq_strip (Φ : ZMod q → ℂ) (s : ℂ) (N : ℕ) :
    ∑ n ∈ range (N + 1), LSeries.term (fun n ↦ Φ (n : ZMod q)) s n
      = periodicSum Φ N * ((N + 1 : ℕ) : ℂ) ^ (-s)
        + ∑ k ∈ range N, periodicSum Φ (k + 1) * cpowDiff (k + 1) s := by sorry
