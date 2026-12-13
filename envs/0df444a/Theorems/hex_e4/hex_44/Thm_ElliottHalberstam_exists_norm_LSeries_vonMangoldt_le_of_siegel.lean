-- Prove2me | Theorems.hex_e4.hex_44.Thm_ElliottHalberstam_exists_norm_LSeries_vonMangoldt_le_of_siegel
-- name    : ElliottHalberstam.exists_norm_LSeries_vonMangoldt_le_of_siegel
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:58:05.55926+00:00
-- url     : https://prove2.me/theorems/e444ade1-baff-5354-8c84-ba13f6640d95
-- title:
--   The Dirichlet series of Λχ(log)^k near Re s = 1, assuming Siegel's theorem
-- statement:
--   Assume Siegel's theorem. For every $k \in \mathbb{N}$ and $\varepsilon > 0$ there are $M, c > 0$ such that for every $q \ge 1$, every non-principal $\chi$ modulo $q$ and every $s = \sigma + it$ with $1 < \sigma \le 2$ and $\sigma - 1 \le c\,q^{-\varepsilon}$,
--   $$\Big|\sum_n\Lambda(n)\chi(n)(\log n)^k n^{-s}\Big| \le M\Big(\big(1 + \log(q(k+1+|s|))\big)^3(\sigma-1)^{-3/4}q^\varepsilon\Big)^{k+1}.$$
--
--   _Role:_ the analytic input to the Perron-type bound for smoothed sums of $\Lambda\chi(\log)^k$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/LogDerivBounds.lean#L189-L290

import Mathlib
import Definitions.hex_e7.hex_cd.Def_EH_LFunctionLowerBounds

open Finset LSeries Filter Topology
open scoped ArithmeticFunction.vonMangoldt
open ElliottHalberstam

theorem ElliottHalberstam.exists_norm_LSeries_vonMangoldt_le_of_siegel (hS : SiegelStatement) (k : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ M > (0 : ℝ), ∃ c > (0 : ℝ), ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 1 < s.re → s.re ≤ 2 → s.re - 1 ≤ c * (q : ℝ) ^ (-ε) →
      ‖LSeries (fun n ↦ χ (n : ZMod q) * (Λ n : ℂ) * ((Real.log n : ℝ) : ℂ) ^ k) s‖
        ≤ M * ((1 + Real.log (q * ((k + 1 : ℕ) + ‖s‖))) ^ 3 * (s.re - 1) ^ (-(3 / 4 : ℝ))
          * (q : ℝ) ^ ε) ^ (k + 1) := by sorry
