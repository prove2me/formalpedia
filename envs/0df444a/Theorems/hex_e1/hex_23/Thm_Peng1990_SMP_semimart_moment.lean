-- Prove2me | Theorems.hex_e1.hex_23.Thm_Peng1990_SMP_semimart_moment
-- name    : Peng1990.SMP.semimart_moment
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T13:58:26.573053+00:00
-- url     : https://prove2.me/theorems/e1239638-7494-5e52-8de8-a7409ff4119b
-- title:
--   Higher moments of Itô semimartingales
-- statement:
--   Throughout, $B=(B^1,\dots,B^d)$ is a standard $d$-dimensional Wiener process on a probability space $(\Omega,\mathcal F,P)$ and $\mathcal F^t=\sigma\{B(s):s\le t\}$ is its natural (uncompleted) filtration. An Itô semimartingale here means a progressive real process $X$ with, for every $t\le T$, almost surely $X(t)=X_0+\int_0^ta(s)\,ds+\sum_j\int_0^t\gamma_j(s)\,dB^j(s)$, where $X_0\in L^2$ and $a,\gamma_j\in L^2_{\mathcal F}(0,T)$ (`IsSemimart`). Let $k\ge1$. If $X$ is an Itô semimartingale whose data satisfy $X_0\in L^{2k}$ and $E\int_0^T(|a|^{2k}+|\gamma_j|^{2k})\,ds<\infty$, then $\sup_{t\le T}E|X(t)|^{2k}<\infty$.
--
--   This is part of the stochastic-calculus layer needed for the maximum principle: the mission's definitions contain no Itô calculus, so isometry, density, moment and product-rule results are proved from scratch.
-- source:
--   S. Peng, A General Stochastic Maximum Principle for Optimal Control Problems, SIAM J. Control Optim. 28(4) (1990) 966-979, https://doi.org/10.1137/0328054. moment estimates in the proof of Lemma 1

import Mathlib
import Definitions.hex_28.hex_94.Def_Peng1990_SMP_Calc

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal Matrix
open Peng1990.SMP

theorem Peng1990.SMP.semimart_moment {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} {P : Measure Ω}
  [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Fin d → ℝ} {T : ℝ≥0} {X : ℝ≥0 → Ω → ℝ} {X0 : Ω → ℝ} {a : ℝ≥0 → Ω → ℝ}
  {γ : Fin d → ℝ≥0 → Ω → ℝ} (hB : Peng1990.SMP.IsStdBrownian P B)
  (hX : Peng1990.SMP.IsSemimart (Peng1990.SMP.brownianFiltration hB) P T B X X0 a γ) (k : ℕ) (hk : 1 ≤ k)
  (h0 : MemLp X0 (↑(2 * k)) P) (ha : Peng1990.SMP.LmF (Peng1990.SMP.brownianFiltration hB) P T (2 * k) a)
  (hγ : ∀ (j : Fin d), Peng1990.SMP.LmF (Peng1990.SMP.brownianFiltration hB) P T (2 * k) (γ j)) :
    MomBdd P T (2 * k) X := by sorry
