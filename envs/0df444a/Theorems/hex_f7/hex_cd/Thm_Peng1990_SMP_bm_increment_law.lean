-- Prove2me | Theorems.hex_f7.hex_cd.Thm_Peng1990_SMP_bm_increment_law
-- name    : Peng1990.SMP.bm_increment_law
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:58:22.684054+00:00
-- url     : https://prove2.me/theorems/f7cd999a-5f27-5854-b8f6-8741c5be4a78
-- title:
--   Brownian increments are centred Gaussian with variance $t-s$
-- statement:
--   Throughout, $B=(B^1,\dots,B^d)$ is a standard $d$-dimensional Wiener process on a probability space $(\Omega,\mathcal F,P)$ and $\mathcal F^t=\sigma\{B(s):s\le t\}$ is its natural (uncompleted) filtration. For $0\le s\le t$ and each coordinate $j$, the increment $B^j(t)-B^j(s)$ has law $\mathcal N(0,t-s)$.
--
--   This is part of the stochastic-calculus layer needed for the maximum principle: the mission's definitions contain no Itô calculus, so isometry, density, moment and product-rule results are proved from scratch.
-- source:
--   S. Peng, A General Stochastic Maximum Principle for Optimal Control Problems, SIAM J. Control Optim. 28(4) (1990) 966-979, https://doi.org/10.1137/0328054. p. 967 (setting)

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem Peng1990.SMP.bm_increment_law {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ} (hB : Peng1990.SMP.IsStdBrownian P B) {s t : ℝ≥0} (hst : s ≤ t)
  (j : Fin d) :
    HasLaw (fun ω => B t ω j - B s ω j) (gaussianReal 0 (t - s)) P := by sorry
