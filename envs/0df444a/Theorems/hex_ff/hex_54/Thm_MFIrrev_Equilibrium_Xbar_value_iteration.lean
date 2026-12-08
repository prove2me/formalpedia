-- Prove2me | Theorems.hex_ff.hex_54.Thm_MFIrrev_Equilibrium_Xbar_value_iteration
-- name    : MFIrrev.Equilibrium.Xbar_value_iteration
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T21:04:47.236435+00:00
-- url     : https://prove2.me/theorems/ff54cc32-bad0-5ce0-98f8-81bb3cae71e8
-- title:
--   Discrete value iteration for problem (4.13): measurability, uniform linear growth and monotonicity
-- statement:
--   Work in the regime-switching setting of Section 2 with $\rho,\delta,c,\kappa>0$ and Assumption 2.1, $2\max(\sigma_1^2,\sigma_2^2)<\rho$. Write $r=\rho+\delta$, $P_j=P(\,\cdot\mid\varepsilon_0=j)$, and let $\ell(y,t)=e^{-rt}(\eta_{\varepsilon_t}-2c\bar X^y_t)$ be the discounted running cost of the stopping problem (4.13). Fix the dyadic step $h=2^{-n}$ and the one-step operator
--
--   $$(\mathcal P_h f)(y,j)=\mathbb E_{P_j}\Big[\int_0^h\ell(y,t)\,dt+e^{-rh}f\big(\bar X^y_h,\varepsilon_h\big)\Big].$$
--
--   Then the finite-horizon value iteration
--
--   $$g_0\equiv\kappa,\qquad g_{k+1}(y,j)=\min\big\{\kappa,\ (\mathcal P_hg_k)(y,j)\big\}$$
--
--   is well defined, and the iterates satisfy:
--
--   1. each $g_k$ is measurable on $\mathbb R\times\{1,2\}$;
--   2. there is a constant $K$, independent of $k$, with $|g_k(y,j)|\le K(1+y)$ for all $k$, all $y\ge0$ and both regimes;
--   3. each $g_k(\cdot,j)$ is non-increasing on $[0,\infty)$.
--
--   These are the hypotheses under which the discrete verification and attainment results apply. Together they make $g_M$ the optimal cost of (4.13) over stopping times on the grid $\{0,h,\dots,Mh\}$, and monotonicity gives this discrete problem a threshold (free-boundary) structure, as for the continuous problem in Proposition 4.2.
--
--   **Formalization Note** The statement asserts the existence of the sequence $g$ and the constant $K$ with these properties; the recursion is required for all $y$, and the bounds and monotonicity for $y\ge0$. Regime index `0` is the paper's regime 1, and `Pcond P S j` is $P_j$.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, eq. (4.13)-(4.14), Assumption 2.1, Proposition 4.2 and Appendix A (proof of Proposition 4.2)

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem Xbar_value_iteration (m : Params) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Setting Ω) (hρ : 0 < m.ρ) (hδ : 0 < m.δ) (hc : 0 < m.c) (hκ : 0 < m.κ)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ) (hS : IsSetting m P S) (Q : Fin 2 → ℝ)
    (n : ℕ) :
    ∃ (g : ℕ → ℝ → Fin 2 → ℝ) (K : ℝ), (∀ k, Measurable fun q : ℝ × Fin 2 => g k q.1 q.2) ∧
      (∀ k y j, 0 ≤ y → |g k y j| ≤ K * (1 + y)) ∧ (∀ y j, g 0 y j = m.κ) ∧
      (∀ k y j, g (k + 1) y j = min m.κ
        (∫ ω', ((∫ t in (0 : ℝ)..(((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ), runCost m S Q y t ω')
          + Real.exp (-(m.ρ + m.δ) * (((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ)) *
            g k (Xbar m S y ((1 : ℝ≥0) / 2 ^ n) ω') (S.ε ((1 : ℝ≥0) / 2 ^ n) ω'))
          ∂(Pcond P S j))) ∧
      (∀ k j y y', 0 ≤ y → y ≤ y' → g k y' j ≤ g k y j) := by sorry
end MFIrrev.Equilibrium
