-- Prove2me | Theorems.hex_df.hex_fd.Thm_Peng1990_SMP_variational_data
-- name    : Peng1990.SMP.variational_data
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:26:38.938417+00:00
-- url     : https://prove2.me/theorems/dffd9793-a47c-5f96-ad4c-c2487f0e8411
-- title:
--   Lemma 1: the variational equations and their estimates
-- statement:
--   Throughout, $B=(B^1,\dots,B^d)$ is a standard $d$-dimensional Wiener process on a probability space $(\Omega,\mathcal F,P)$, $\mathcal F^t=\sigma\{B(s):s\le t\}$ is its natural (uncompleted) filtration, and $L^2_{\mathcal F}(0,T)$ denotes the progressively measurable processes $H$ with $E\int_0^T|H(s)|^2ds<\infty$. We use the mission's control problem: state equation $dx=g(x,v)\,dt+\sum_j\sigma^j(x,v)\,dB^j$, $x(0)=x_0$, admissible controls $v$ (progressive, $U$-valued, all moments bounded), cost $J(v)=E\big[\int_0^Tl(x,v)\,dt+h(x(T))\big]$, under Assumption 3 of the paper. For an admissible $u$ with state $y$, $v_0\in U$, a progressive set $D$ and $\tau<T$, the spike perturbation is $u^\varepsilon=v_0$ on $D\cap\{\tau\le s\le\tau+\varepsilon\}$ and $u^\varepsilon=u$ elsewhere. Let $x^\varepsilon$ be the state of $u^\varepsilon$ for each $\varepsilon>0$. Then there are processes $y_1^\varepsilon,y_2^\varepsilon$ such that, for every $\varepsilon>0$:
--   1. $y_1^\varepsilon$ solves the first variational equation (5): $y_1(0)=0$,
--   $$dy_1=\big[g_x(y,u)y_1+g(y,u^\varepsilon)-g(y,u)\big]dt+\sum_j\big[\sigma^j_x(y,u)y_1+\sigma^j(y,u^\varepsilon)-\sigma^j(y,u)\big]dB^j ;$$
--   2. $y_2^\varepsilon$ solves the second variational equation (6): $y_2(0)=0$,
--   $$dy_2=\big[g_xy_2+\tfrac12g_{xx}y_1y_1+(g_x(y,u^\varepsilon)-g_x(y,u))y_1\big]dt+\sum_j\big[\sigma^j_xy_2+\tfrac12\sigma^j_{xx}y_1y_1+(\sigma^j_x(y,u^\varepsilon)-\sigma^j_x(y,u))y_1\big]dB^j ;$$
--   3. $y_1^\varepsilon,y_2^\varepsilon,x^\varepsilon$ have all moments bounded on $[0,T]$;
--
--   and moreover the estimates of Lemma 1 hold: for every $m$ there is $C_m$ with, for $0<\varepsilon\le1$ and $t\le T$,
--   $$E|y_1^\varepsilon(t)|^{2m}\le C_m\varepsilon^m,\qquad E|y_2^\varepsilon(t)|^{2m}\le C_m\varepsilon^{2m},\qquad E|x^\varepsilon(t)-y(t)|^{2m}\le C_m\varepsilon^m,$$
--   and $\sup_{t\le T}E|x^\varepsilon(t)-y(t)-y_1^\varepsilon(t)-y_2^\varepsilon(t)|^2=o(\varepsilon^2)$ as $\varepsilon\downarrow0$.
--
--   This is one step of the proof of the stochastic maximum principle (Peng 1990).
-- source:
--   S. Peng, A General Stochastic Maximum Principle for Optimal Control Problems, SIAM J. Control Optim. 28(4) (1990) 966-979, https://doi.org/10.1137/0328054. Lemma 1 and variational equations (5)-(6)

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem Peng1990.SMP.variational_data {Ω : Type*} [mΩ : MeasurableSpace Ω] {n k d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ} {cp : Peng1990.SMP.ControlProblem n k d} {y : ℝ≥0 → Ω → Fin n → ℝ}
  {u : ℝ≥0 → Ω → Fin k → ℝ} {D : Set (ℝ≥0 × Ω)} {v0 : Fin k → ℝ} (hB : Peng1990.SMP.IsStdBrownian P B)
  (h3 : Peng1990.SMP.Assumption3 cp) (hu : Peng1990.SMP.IsAdmissible cp (Peng1990.SMP.brownianFiltration hB) P u)
  (hy : Peng1990.SMP.SolvesState cp (Peng1990.SMP.brownianFiltration hB) P B u y) (hv0 : v0 ∈ cp.U)
  (hD : Peng1990.SMP.ProgSet (Peng1990.SMP.brownianFiltration hB) D) (τ : ℝ≥0) (hτ : τ < cp.T)
  (xε : ℝ → ℝ≥0 → Ω → Fin n → ℝ)
  (hxε :
    ∀ ε > 0,
      Peng1990.SMP.SolvesState cp (Peng1990.SMP.brownianFiltration hB) P B (Peng1990.SMP.perturb u D τ ε v0) (xε ε)) :
    ∃ y1 y2, VarData cp (brownianFiltration hB) P B y u D τ v0 xε y1 y2 := by sorry
