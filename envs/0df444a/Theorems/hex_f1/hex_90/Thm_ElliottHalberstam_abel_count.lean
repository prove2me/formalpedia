-- Prove2me | Theorems.hex_f1.hex_90.Thm_ElliottHalberstam_abel_count
-- name    : ElliottHalberstam.abel_count
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:49:45.874672+00:00
-- url     : https://prove2.me/theorems/f190a0d0-8dbb-51ad-84f5-2b105c2e9873
-- title:
--   Abel summation from log-weighted sums to counts
-- statement:
--   For $f : \mathbb{N} \to \mathbb{R}$ with $f(1) = 0$ and $N \ge 2$,
--   $$\sum_{m=1}^{N}f(m) = \frac{1}{\log N}\sum_{m=1}^{N}f(m)\log m + \sum_{n=2}^{N-1}\Big(\sum_{m=1}^{n}f(m)\log m\Big)\Big(\frac{1}{\log n} - \frac{1}{\log(n+1)}\Big).$$
--
--   _Role:_ partial summation used to pass from the $\vartheta$ form to the $\pi$ form.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/PartialSummation.lean#L30-L48

import Mathlib
import Definitions.hex_d8.hex_18.Def_EH_PartialSummation

open Finset Real ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.abel_count (f : ℕ → ℝ) (hf : f 1 = 0) {N : ℕ} (hN : 2 ≤ N) :
    ∑ m ∈ Ioc 0 N, f m = (∑ m ∈ Ioc 0 N, f m * Real.log m) / Real.log N +
      ∑ n ∈ Ico 2 N, (∑ m ∈ Ioc 0 n, f m * Real.log m) *
        (1 / Real.log n - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by sorry
