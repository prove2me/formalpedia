-- Prove2me | Theorems.hex_f4.hex_d4.Thm_DynPrincipalAgent_HJB_remark_4_3_lower_barrier
-- name    : DynPrincipalAgent.HJB.remark_4_3_lower_barrier
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:48:38.15782+00:00
-- url     : https://prove2.me/theorems/f4d47b0b-e424-5fae-9175-8bcb1d1788c4
-- title:
--   Remark 4.3: $u_1(\theta;t,\underline L^\theta_t)=\bar u_0(t)$ — immediate quitting on the lower barrier
-- statement:
--   Let Assumption 2.2 hold, fix a type $\theta$, and assume that $s\mapsto I^h(\theta;s,0)$ is Borel measurable on $[0,\infty)$. Let $g$ be any new-hire value function, and let
--   $$
--   u_g(\theta;t,x)=\sup_{(\eta,Z)\in\mathcal A^\theta_{t,x}}\mathbb E^{\theta,Z}\Big[\int_t^{\tau}\big(I^h(\theta;s,Z_s)-\eta_s\big)ds+g(\tau)\mathbf 1_{\{\tau<T\}}\Big],\qquad \tau=\tau^{\theta;t,x,\eta,Z},
--   $$
--   be the value with one quitting (so $u_g=u_1$ for $g=\bar u_0$, and $u_g=u_n$ for $g=\bar u_{n-1}$). Then for $0\le t<T$ with $\underline L^\theta_t\le\overline L^\theta_t$,
--   $$
--   u_g\big(\theta;t,\underline L^\theta_t\big)=g(t).
--   $$
--   In particular
--   $$u_1\big(\theta;t,\underline L^\theta_t\big)=\bar u_0(t)=\sup_{\tilde\theta}V^P_0(\tilde\theta;t)-c^P_t .$$
--
--   This is the observation of Remark 4.3: a contract started on the lower barrier is quit immediately, because the quitting time $\tau^{\theta;t,x,\eta,Z}$ is the first time the agent's continuation utility touches $\underline L^\theta$. The principal then pays nothing to the current agent and receives the new-hire value $g(t)$. Since $g(t)$ may lie strictly below $-C_0(T-t)$, which is the limit of the values from the interior, this shows that monotonicity and continuity of $u_1$ can fail at $x=\underline L^\theta_t$.
--
--   **Formalization Note** The value is `uWith g` (the supremum of `valSetWith`). The measurability hypothesis guarantees that the value set is nonempty; it makes the zero-sensitivity effort progressively measurable including $s>T$, where `Model.Ih` is unconstrained.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Remark 4.3, p. 18: "However, for x = L̲^θ_t, the agent quits immediately at t, and thus u1(t, L̲^θ_t) = ū0(t) = sup_θ̃ V^P_0(θ̃; t) − c^P_t"; u1 from (3.9), p. 16, and u_n from (5.1), p. 26.

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Definitions.hex_d9.hex_7a.Def_DynPrincipalAgent_HJB_SelfEnforcing

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem remark_4_3_lower_barrier {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (hIh : Measurable fun s : ℝ => M.Ih θ s 0) (g : ℝ → ℝ) (t : ℝ) (ht0 : 0 ≤ t)
    (htT : t < M.T) (hLL : M.Lund θ t ≤ M.Lbar θ t) :
    M.uWith S g θ t (M.Lund θ t) = g t := by sorry
end DynPrincipalAgent.HJB
