-- Prove2me | Theorems.hex_ee.hex_bd.Thm_ThreePrimes_exists_norm_LSeries_vmSubLog_le
-- name    : ThreePrimes.exists_norm_LSeries_vmSubLog_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:18:14.805794+00:00
-- url     : https://prove2.me/theorems/eebda67b-57f4-52fc-b56e-ed5184e4fbb0
-- title:
--   Σ (Λ(n) − 1)(log n)^k n^(−s) on 1 < Re s ≤ 2
-- statement:
--   Let $v_k(n) = (\Lambda(n) - 1)(\log n)^k$ (`vmSubLog`). For $k \in \mathbb N$ there is $M > 0$ with
--   $$\Big|\sum_n \frac{v_k(n)}{n^s}\Big| \le M\Big((1 + \log(k + 1 + |s|))^3(\operatorname{Re} s - 1)^{-3/4}\Big)^{k+1}$$
--   for all $1 < \operatorname{Re} s \le 2$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/ZetaDBound.lean#L119-L167

import Mathlib
import Definitions.hex_a5.hex_da.Def_TP_ThreePrimes_ZetaDBound

open Finset
open scoped ArithmeticFunction.vonMangoldt
open ThreePrimes
open ElliottHalberstam

theorem ThreePrimes.exists_norm_LSeries_vmSubLog_le (k : ℕ) :
    ∃ M > (0 : ℝ), ∀ s : ℂ, 1 < s.re → s.re ≤ 2 →
      ‖LSeries (vmSubLog k) s‖
        ≤ M * ((1 + Real.log ((k + 1 : ℕ) + ‖s‖)) ^ 3 * (s.re - 1) ^ (-(3 / 4 : ℝ))) ^ (k + 1) := by sorry
