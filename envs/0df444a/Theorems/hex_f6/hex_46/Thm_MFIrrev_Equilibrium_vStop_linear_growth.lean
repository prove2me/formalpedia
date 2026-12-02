-- Prove2me | Theorems.hex_f6.hex_46.Thm_MFIrrev_Equilibrium_vStop_linear_growth
-- name    : MFIrrev.Equilibrium.vStop_linear_growth
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:19:56.840172+00:00
-- url     : https://prove2.me/theorems/f646bde6-13c1-5716-ba21-290c5e057a19
-- title:
--   Linear growth of the optimal stopping value $v$ of (4.13)
-- statement:
--   Under the standing assumptions of Section 2 and Assumption 2.1 ($2\max(\sigma_1^2,\sigma_2^2)<\rho$), the value function $v$ of the optimal stopping problem (4.13),
--   $$v(x,i)=\inf_{\tau}\ \bar{\mathbb E}_{(x,i)}\Big[\int_0^\tau e^{-(\rho+\delta)t}\big(\eta_{\varepsilon_t}-2c\bar X_t\big)\,dt+\kappa e^{-(\rho+\delta)\tau}\Big],$$
--   has at most linear growth in $x$: there is a constant $C$ such that
--   $$|v(x,i)|\le C(1+x)\qquad\text{for all }x>0,\ i=1,2 .$$
--
--   This is the growth property of $v$ used in the proof of Proposition 4.3 to obtain the quadratic growth of $V(x,i)=k_i+\int_{a_i}^x v(y,i)\,dy$ required by the verification theorem; it is also the property invoked when the free constants $M_3=M_4=0$ are chosen on p. 18.
--
--   **Formalization Note** `vStop` is the real infimum over $\mathbb F$-stopping times of the conditional expectations of the payoffs `stopPayoff`; regime index `0` is the paper's regime 1.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, (4.13); p. 18 ('to guarantee a linear growth for v(x,i)'); Appendix A, proof of Proposition 4.3 (p. 28)

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem vStop_linear_growth (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j)
    (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (hρ : 0 < m.ρ) (hc : 0 < m.c) (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hα0 : 0 < m.α) (hα1 : m.α < 1) (hφρδ : ∀ j, m.ρ + m.δ < m.φ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (Q : Fin 2 → ℝ) (hQ : ∀ j, 0 < Q j) :
    ∃ C : ℝ, ∀ j, ∀ y : ℝ, 0 < y → |vStop m P S Q y j| ≤ C * (1 + y) := by sorry
end MFIrrev.Equilibrium
