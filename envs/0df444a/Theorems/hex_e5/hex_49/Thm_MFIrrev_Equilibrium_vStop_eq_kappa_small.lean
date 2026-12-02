-- Prove2me | Theorems.hex_e5.hex_49.Thm_MFIrrev_Equilibrium_vStop_eq_kappa_small
-- name    : MFIrrev.Equilibrium.vStop_eq_kappa_small
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:17:55.092753+00:00
-- url     : https://prove2.me/theorems/e5490c0b-0455-5c2e-9f42-bd13a3a3cdd6
-- title:
--   Immediate stopping is optimal for small capacities, uniformly in $Q$
-- statement:
--   Assume the standing assumptions of Section 2 and Assumption 2.1, and in addition $\varphi_i>(\rho+\delta)\kappa$ for $i=1,2$. For $Q\in(0,\infty)^2$ let
--
--   $$v^Q(x,i)=\inf_{\tau}\ \bar{\mathbb E}_{(x,i)}\Big[\int_0^\tau e^{-(\rho+\delta)t}\big(\eta^Q_{\varepsilon_t}-2c\bar X_t\big)\,dt+\kappa e^{-(\rho+\delta)\tau}\Big]$$
--
--   be the value function of the optimal stopping problem (4.13), where $\eta^Q_j=\varphi_j+\zeta_jQ_j^{-\alpha}$ and $\bar X$ is the process (4.14) started at $x$.
--
--   Then there is $x_0>0$, **independent of $Q$**, such that immediate stopping is optimal for all small initial capacities:
--
--   $$v^Q(x,i)=\kappa\qquad\text{for all }Q\in(0,\infty)^2,\ i\in\{1,2\},\ 0<x\le x_0 .$$
--
--   In the proof of Theorem 4.1 (Step 3) this is the statement that the auxiliary problem $\underline v$, obtained by replacing $\eta^Q_i$ with its lower bound $\varphi_i$, has a threshold $\underline a_i>0$. Since $v^Q\ge\underline v$, the stopping region of every $v^Q$ contains $(0,\underline a_i]$, which gives the uniform lower bound $a_i(Q)\ge\underline a_i$ on the free boundaries.
--
--   **Formalization Note** `vStop m P S Q x j` is $v^Q(x,j)$; regime index `0` is the paper's regime 1. The hypothesis $\varphi_i>(\rho+\delta)\kappa$ is the correct form of the paper's condition $\varphi_i>\rho+\delta$ in Step 3, which omits the factor $\kappa$.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, proof of Theorem 4.1, Step 3 (pp. 23–24): v^Q ≥ v̲ and a_i(Q) ≥ a̲_i ∈ (0, (φ_i − (ρ+δ))/(2c))

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem vStop_eq_kappa_small (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j)
    (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (hρ : 0 < m.ρ) (hc : 0 < m.c) (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hα0 : 0 < m.α) (hα1 : m.α < 1) (hφρδ : ∀ j, m.ρ + m.δ < m.φ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    (hpin : ∀ j, (m.ρ + m.δ) * m.κ < m.φ j)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S) :
    ∃ x0 : ℝ, 0 < x0 ∧ ∀ Q : Fin 2 → ℝ, (∀ j, 0 < Q j) → ∀ j, ∀ y : ℝ, 0 < y → y ≤ x0 →
      vStop m P S Q y j = m.κ := by sorry
end MFIrrev.Equilibrium
