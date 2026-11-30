-- Prove2me | Theorems.hex_ea.hex_b8.Thm_Peng1990_SMP_first_adjoint_exists
-- name    : Peng1990.SMP.first_adjoint_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:58:44.88743+00:00
-- url     : https://prove2.me/theorems/eab8b2f0-4e28-5b58-9440-97dc7ac1f743
-- title:
--   Existence of the first-order adjoint process (19)
-- statement:
--   Throughout, $B=(B^1,\dots,B^d)$ is a standard $d$-dimensional Wiener process on a probability space $(\Omega,\mathcal F,P)$ and $\mathcal F^t=\sigma\{B(s):s\le t\}$ is its natural (uncompleted) filtration. Let $(g,\sigma,l,h)$ be the data of the control problem (1)-(2) satisfying Assumption (3), with control domain $U$ and horizon $T$, driven by $B$ with filtration $(\mathcal F^t)$. If $u$ is admissible with trajectory $y$, there exist adapted $(p,K)\in L^2_{\mathcal F}(0,T;\mathbb R^n)\times(L^2_{\mathcal F}(0,T;\mathbb R^n))^d$ solving
--   $$-dp=\Big[g_x^*p+\sum_j\sigma_x^{j*}K_j+l_x\Big](y,u)\,dt-\sum_jK_j\,dB^j,\qquad p(T)=h_x(y(T)).$$
--
--   This is part of the stochastic-calculus layer needed for the maximum principle: the mission's definitions contain no Itô calculus, so isometry, density, moment and product-rule results are proved from scratch.
-- source:
--   S. Peng, A General Stochastic Maximum Principle for Optimal Control Problems, SIAM J. Control Optim. 28(4) (1990) 966-979, https://doi.org/10.1137/0328054. p. 975, eq. (19)

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem Peng1990.SMP.first_adjoint_exists {Ω : Type*} [mΩ : MeasurableSpace Ω] {n k d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ} {cp : Peng1990.SMP.ControlProblem n k d} {y : ℝ≥0 → Ω → Fin n → ℝ}
  {u : ℝ≥0 → Ω → Fin k → ℝ} (hB : Peng1990.SMP.IsStdBrownian P B) (h3 : Peng1990.SMP.Assumption3 cp)
  (hu : Peng1990.SMP.IsAdmissible cp (Peng1990.SMP.brownianFiltration hB) P u)
  (hy : Peng1990.SMP.SolvesState cp (Peng1990.SMP.brownianFiltration hB) P B u y) :
    ∃ p K, SolvesFirstAdjoint cp (brownianFiltration hB) P B y u p K := by sorry
