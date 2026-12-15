-- Prove2me | Theorems.hex_e5.hex_42.Thm_Noncomputability_Advances_rate_extrema
-- name    : Noncomputability.Advances.rate_extrema
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:17:13.026043+00:00
-- url     : https://prove2.me/theorems/e54297a4-85db-5164-b748-9cbe074c4e77
-- title:
--   Attainment of coherent information and minimum output entropy at every length
-- statement:
--   Fix a finite-dimensional channel $N$ and $n\ge1$. Let $Y$ and $Z$ denote the receiver and environment of $N^{\otimes n}$, and write $S$ for entropy in bits. The optimized coherent information $q_n$ and minimum output entropy $h_n$, both per use, satisfy
--
--   $$
--   q_n=\max_\rho\frac{S(Y)_\rho-S(Z)_\rho}{n},
--   \qquad h_n=\min_{\|v\|=1}\frac{S(Y)_v}{n}.
--   $$
--
--   Both extrema are attained. The first allows mixed input states $\rho$, and the second uses pure inputs $v$. In both cases the input can be entangled across the entire block.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Section I, lines 102–133.

import Definitions.hex_e2.hex_6b.Def_NCModel
open Noncomputability
open Nonadditivity Entropy Channels RegularizedHolevo

theorem Noncomputability.Advances.rate_extrema (T : Channel) (n : ℕ) :
    let N := positiveTensorPower T.kraus n
    (∃ ρ, Channel.coherent N ρ / Real.log 2 / (↑(n+1 : ℕ) : ℝ) = T.q n) ∧
    (∃ (v : PositiveTensorIndex (Fin T.input) n → ℂ)
      (hv : ∑ i, Complex.normSq (v i) = 1),
      (N.output (pureState v hv)).vonNeumann / Real.log 2 / (↑(n+1 : ℕ) : ℝ) = T.h n) := by sorry
