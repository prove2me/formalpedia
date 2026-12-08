-- Prove2me | Theorems.hex_fd.hex_08.Thm_MFIrrev_Equilibrium_Xbar_grid_verification
-- name    : MFIrrev.Equilibrium.Xbar_grid_verification
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T20:51:44.518357+00:00
-- url     : https://prove2.me/theorems/fd08536c-a769-5033-891e-a6351e3beb51
-- title:
--   Discrete dynamic programming lower bound for grid stopping times in problem (4.13)
-- statement:
--   Work in the regime-switching setting of Section 2 with $\rho>0$, $\delta>0$, write $r=\rho+\delta$, and let $P_j=P(\,\cdot\mid\varepsilon_0=j)$. For $y\ge0$ let $\ell(y,t)=e^{-rt}(\eta_{\varepsilon_t}-2c\bar X^y_t)$ be the discounted running cost of the stopping problem (4.13), and for a random time $\sigma$ let
--
--   $$J(x;\sigma)=\int_0^{\sigma}\ell(x,t)\,dt+\kappa\,e^{-r\sigma}$$
--
--   be its payoff.
--
--   Fix the dyadic step $h=2^{-n}$ and a horizon $M\in\mathbb N$. For a measurable $f:\mathbb R\times\{1,2\}\to\mathbb R$ of linear growth define the one-step operator
--
--   $$(\mathcal P_h f)(y,j)=\mathbb E_{P_j}\Big[\int_0^h\ell(y,t)\,dt+e^{-rh}f\big(\bar X^y_h,\varepsilon_h\big)\Big].$$
--
--   Let $g_0,g_1,\dots$ be measurable functions on $\mathbb R\times\{1,2\}$ with a common linear growth bound $|g_k(y,j)|\le K(1+y)$ for $y\ge0$. Assume they are dominated by the Bellman recursion: for all $k$, $y\ge0$ and $j$,
--
--   $$g_0(y,j)\le\kappa,\qquad g_{k+1}(y,j)\le\min\big\{\kappa,\ (\mathcal P_h g_k)(y,j)\big\}.$$
--
--   Then for every $x\ge0$, every regime $i$, and every $\mathbb F$-stopping time $\sigma$ with values in the grid $\{0,h,2h,\dots,Mh\}$, the payoff $J(x;\sigma)$ is $P_i$-integrable and
--
--   $$g_M(x,i)\le\mathbb E_{P_i}\big[J(x;\sigma)\big].$$
--
--   This is the verification (lower bound) half of discrete-time dynamic programming for the stopping problem (4.13): the finite-horizon value iteration $g_{k+1}=\min\{\kappa,\mathcal P_h g_k\}$, $g_0=\kappa$, gives a lower bound for the cost of every grid stopping rule. It is used to approximate the value function $v$ of (4.13) and to identify the hitting time of Proposition 4.2(iii) as an optimal stopping time.
--
--   **Formalization Note** `Pcond P S j` is $P_j$ and regime index `0` is the paper's regime 1; `stopPayoff` is $J$; the grid points are written $(k:\mathbb R_{\ge0})/2^n$. The operator $\mathcal P_h$ is spelled out inside the hypothesis on $g_{k+1}$.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, eq. (4.13)-(4.14), Proposition 4.2(iii) and Appendix A (proof of Proposition 4.2: 'standard arguments based on strong Markov property')

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem Xbar_grid_verification (m : Params) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Setting Ω) (hρ : 0 < m.ρ) (hδ : 0 < m.δ) (hS : IsSetting m P S) (Q : Fin 2 → ℝ)
    (n M : ℕ) (g : ℕ → ℝ → Fin 2 → ℝ)
    (hg : ∀ k, Measurable fun q : ℝ × Fin 2 => g k q.1 q.2) (K : ℝ)
    (hgb : ∀ k y j, 0 ≤ y → |g k y j| ≤ K * (1 + y))
    (hg0 : ∀ y j, 0 ≤ y → g 0 y j ≤ m.κ)
    (hgk : ∀ k y j, 0 ≤ y → g (k + 1) y j ≤ m.κ ∧ g (k + 1) y j ≤
      ∫ ω', ((∫ t in (0 : ℝ)..(((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ), runCost m S Q y t ω')
        + Real.exp (-(m.ρ + m.δ) * (((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ)) *
          g k (Xbar m S y ((1 : ℝ≥0) / 2 ^ n) ω') (S.ε ((1 : ℝ≥0) / 2 ^ n) ω')) ∂(Pcond P S j))
    (x : ℝ) (hx : 0 ≤ x) (σ : Ω → WithTop ℝ≥0) (hσ : IsStoppingTime S.ℱ σ)
    (hσg : ∀ ω, ∃ k ≤ M, σ ω = (((k : ℝ≥0) / 2 ^ n : ℝ≥0) : WithTop ℝ≥0)) (i : Fin 2) :
    Integrable (stopPayoff m S Q x σ) (Pcond P S i) ∧
      g M x i ≤ ∫ ω, stopPayoff m S Q x σ ω ∂(Pcond P S i) := by sorry
end MFIrrev.Equilibrium
