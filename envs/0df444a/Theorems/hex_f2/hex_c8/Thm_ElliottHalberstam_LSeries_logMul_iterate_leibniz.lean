-- Prove2me | Theorems.hex_f2.hex_c8.Thm_ElliottHalberstam_LSeries_logMul_iterate_leibniz
-- name    : ElliottHalberstam.LSeries_logMul_iterate_leibniz
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:57:18.983035+00:00
-- url     : https://prove2.me/theorems/f2c85b3b-8dea-54a3-b3c2-e2335245bf9a
-- title:
--   Leibniz identities for Dirichlet series
-- statement:
--   Let $f, g : \mathbb{N} \to \mathbb{C}$ have abscissa of absolute convergence at most $1$, and suppose $L(\log\cdot g, s) = L(f,s)L(g,s)$ for $\mathrm{Re}\,s > 1$. Then for every $m \in \mathbb{N}$ and $\mathrm{Re}\,s > 1$,
--   $$L(\log^{m+1}\cdot\,g, s) = \sum_{i+j=m}\binom mi L(\log^i\cdot f, s)\,L(\log^j\cdot g, s),$$
--   where $L(h, s) = \sum_n h(n)n^{-s}$ and $\log^i\cdot f$ is $n \mapsto (\log n)^i f(n)$.
--
--   _Role:_ expresses $L$-series of $\Lambda\chi(\log)^k$ through derivatives of $L(s,\chi)$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/LogDerivBounds.lean#L34-L71

import Mathlib
import Definitions.hex_e7.hex_cd.Def_EH_LFunctionLowerBounds

open Finset LSeries Filter Topology
open scoped ArithmeticFunction.vonMangoldt
open ElliottHalberstam

theorem ElliottHalberstam.LSeries_logMul_iterate_leibniz {f g : ℕ → ℂ} (hf : abscissaOfAbsConv f ≤ 1)
    (hg : abscissaOfAbsConv g ≤ 1)
    (h0 : ∀ s : ℂ, 1 < s.re → LSeries (logMul g) s = LSeries f s * LSeries g s) :
    ∀ (m : ℕ) (s : ℂ), 1 < s.re → LSeries (logMul^[m + 1] g) s
      = ∑ ij ∈ antidiagonal m, (m.choose ij.1 : ℂ)
          * (LSeries (logMul^[ij.1] f) s * LSeries (logMul^[ij.2] g) s) := by sorry
