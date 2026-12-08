-- Prove2me | Theorems.hex_f8.hex_64.Thm_MFIrrev_Equilibrium_vStop_le_payoff
-- name    : MFIrrev.Equilibrium.vStop_le_payoff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T21:09:20.244472+00:00
-- url     : https://prove2.me/theorems/f86498dc-ac6b-5e6a-936a-ffb6114fc7ad
-- title:
--   The value $v$ of (4.13) is a lower bound for every expected payoff
-- statement:
--   In the setting of Section 2 with $\rho,\delta,c,\kappa>0$, $\phi_j,\zeta_j>0$, Assumption 2.1 ($2\max_j\sigma_j^2<\rho$) and positive aggregate productions $Q_j>0$, let
--
--   $$J(x;\tau)=\int_0^{\tau}e^{-(\rho+\delta)t}\big(\eta_{\varepsilon_t}-2c\bar X^x_t\big)dt+\kappa e^{-(\rho+\delta)\tau}$$
--
--   be the payoff of (4.13) for a stopping time $\tau$ (with $e^{-(\rho+\delta)\infty}=0$), and $v(x,i)=\inf_\tau\mathbb E_{(x,i)}[J(x;\tau)]$ the value function.
--
--   Then for every $x\ge0$, every regime $i$ and every $\mathbb F$-stopping time $\tau$ with values in $[0,\infty]$, the payoff $J(x;\tau)$ is integrable under $P_{(x,i)}=P(\,\cdot\mid\varepsilon_0=i)$, and
--
--   $$v(x,i)\le\mathbb E_{(x,i)}\big[J(x;\tau)\big].$$
--
--   This records that the infimum in (4.13) is a genuine infimum over integrable payoffs: the expected payoffs are bounded below, so the value is a lower bound for each of them.
--
--   **Formalization Note** `vStop` is defined as a real `iInf`; the content of the statement is that the family of expected payoffs is bounded below, so that `iInf` is the infimum.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, eq. (4.13)-(4.14), standing assumptions of Section 2 (p. 5) and Assumption 2.1; definition (4.13) of the value function

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem vStop_le_payoff (m : Params) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω)
    (hρ : 0 < m.ρ) (hδ : 0 < m.δ) (hc : 0 < m.c)
    (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ) (hS : IsSetting m P S)
    (Q : Fin 2 → ℝ) (hQ : ∀ j, 0 < Q j) (x : ℝ) (hx : 0 ≤ x) (i : Fin 2)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime S.ℱ τ) :
    Integrable (stopPayoff m S Q x τ) (Pcond P S i) ∧
      vStop m P S Q x i ≤ ∫ ω, stopPayoff m S Q x τ ω ∂(Pcond P S i) := by sorry
end MFIrrev.Equilibrium
