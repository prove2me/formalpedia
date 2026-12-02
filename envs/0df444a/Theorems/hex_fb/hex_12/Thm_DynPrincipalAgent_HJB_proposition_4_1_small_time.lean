-- Prove2me | Theorems.hex_fb.hex_12.Thm_DynPrincipalAgent_HJB_proposition_4_1_small_time
-- name    : DynPrincipalAgent.HJB.proposition_4_1_small_time
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:07:28.93448+00:00
-- url     : https://prove2.me/theorems/fb123567-06e4-493c-b2e3-3766a342e120
-- title:
--   Proposition 4.1 (proof): $\mathbb Q(\inf_{[t,t+h]}(J_s-J_t)\le-c)\to0$ as $h\downarrow0$ for continuous paths
-- statement:
--   Let $\mathbb Q$ be a finite measure on a measurable space $\Omega$, let $0\le t<T$, and let $(J_s)_{s\ge0}$ be a real process such that each $J_s$ is ($\mathbb Q$-a.e.) measurable and almost every path $s\mapsto J_s$ is continuous on $[t,T]$. Then for every $c>0$,
--   $$
--   \lim_{h\downarrow0}\ \mathbb Q\Big(\exists\, s\in[t,t+h]:\ J_s-J_t\le -c\Big)=0 .
--   $$
--   In particular $\mathbb Q\big(\inf_{t\le s\le t+h}(J_s-J_t)\le-c\big)\to0$ as $h\downarrow0$ (apply the statement with $c/2$).
--
--   This is the last step of the proof of Proposition 4.1 (monotonicity of $u_1$ in $x$). There $J_s=\int_0^sZ_r\,dB^{\theta,Z}_r$ under $\mathbb Q=\mathbb P^{\theta,Z}$, $h=t_n=\delta/n$ and $c=(x-\underline L^\theta_0)/2$. The estimate gives $\mathbb P^{\theta,Z}(\tau_n<t_n)\to0$, hence (4.10): $J_1(\theta;0,x+\delta,\eta,Z)\le\liminf_n J_1(\theta;0,x,\eta^n,Z^n)\le u_1(\theta;0,x)$.
--
--   **Formalization Note** Time is indexed by $\mathbb R_{\ge0}$. Only continuity of paths on $[t,T]$ is used, which is what the continuous version of the stochastic integral in `IsStochInt` provides; no measurability of the (uncountable) event itself is assumed.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, proof of Proposition 4.1, p. 21: "P^{θ,Z}(τn < tn) ≤ P^{θ,Z}( inf_{0≤s≤tn} ∫_0^s Z_r dB^{θ,Z}_r ≤ −(x − L^θ_0)/2 ) → 0, as n → ∞."

import Mathlib

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace DynPrincipalAgent.HJB
theorem proposition_4_1_small_time {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω) [IsFiniteMeasure Q]
    (J : ℝ≥0 → Ω → ℝ) (hJm : ∀ s, AEMeasurable (J s) Q) (t T : ℝ≥0) (htT : t < T)
    (hcont : ∀ᵐ ω ∂Q, ContinuousOn (fun s => J s ω) (Icc t T)) (c : ℝ) (hc : 0 < c) :
    Tendsto (fun h : ℝ≥0 => Q {ω | ∃ s ∈ Icc t (t + h), J s ω - J t ω ≤ -c}) (𝓝 0) (𝓝 0) := by sorry
end DynPrincipalAgent.HJB
