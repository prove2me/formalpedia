-- Prove2me | Theorems.hex_e4.hex_77.Thm_DynPrincipalAgent_HJB_eq_4_1_sup_at_reservation
-- name    : DynPrincipalAgent.HJB.eq_4_1_sup_at_reservation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T14:02:45.912599+00:00
-- url     : https://prove2.me/theorems/e477f61f-5f8c-5588-bbe0-9574fbf5ff08
-- title:
--   (4.1): $\sup_{R^\theta_t\le x\le\overline L^\theta_t}u_1(\theta;t,x)=u_1(\theta;t,R^\theta_t)$
-- statement:
--   Let Assumptions 2.2 and 3.1 hold and fix a type $\theta$ and $0\le t<T$. For a bounded measurable new-hire value $g$, let $u_g(\theta;t,x)$ be the principal's value with at most one quitting, with $u_1=u_g$ for $g=\bar u_0$ (3.9). Assume that the value set of $u_g(\theta;t,x)$ is nonempty for $x\in(R^\theta_t,\overline L^\theta_t]$ and bounded above at $x=R^\theta_t$. Then
--   $$
--   \sup_{R^\theta_t\le x\le \overline L^\theta_t}u_g(\theta;t,x)\;=\;u_g(\theta;t,R^\theta_t).
--   $$
--
--   By Proposition 3.8, $V^P_1(\theta;t)$ equals the left-hand side for $g=\bar u_0$. This identity is the step by which the paper obtains (4.1), $V^P_1(\theta;t)=u_1(\theta;t,R^\theta_t)$: the principal does best by promising the agent exactly his reservation utility. It follows from the monotonicity in Proposition 4.1, because $\underline L^\theta_t=R^\theta_t-c^\theta_t<R^\theta_t$.
--
--   **Formalization Note** $u_g$ is `Model.uWith`. The nonemptiness and boundedness hypotheses exclude the convention $\sup\emptyset=0$. $V^P_1$ is not among the platform definitions, so the statement is the identity for $u_g$ that yields (4.1).
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Proposition 4.1, p. 17, eq. (4.1) ("Consequently, V^P_1(θ; t) = u1(θ; t, R^θ_t)"), and p. 19: "(4.1) follows directly from Proposition 3.8 and the monotonicity of u1"; Proposition 3.8, eq. (3.10), p. 15.

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Definitions.hex_d9.hex_7a.Def_DynPrincipalAgent_HJB_SelfEnforcing

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem eq_4_1_sup_at_reservation {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.Standing) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (g : ℝ → ℝ) (hgm : Measurable g) (K : ℝ) (hK : ∀ s, |g s| ≤ K)
    (t : ℝ) (ht0 : 0 ≤ t) (htT : t < M.T)
    (hne : ∀ x ∈ Ioc (M.R θ t) (M.Lbar θ t), (M.valSetWith S g θ t.toNNReal x).Nonempty)
    (hbdd : BddAbove (M.valSetWith S g θ t.toNNReal (M.R θ t))) :
    sSup ((fun x => M.uWith S g θ t x) '' Icc (M.R θ t) (M.Lbar θ t)) =
      M.uWith S g θ t (M.R θ t) := by sorry
end DynPrincipalAgent.HJB
