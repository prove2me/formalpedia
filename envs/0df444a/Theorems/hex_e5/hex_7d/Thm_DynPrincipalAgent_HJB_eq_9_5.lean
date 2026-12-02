-- Prove2me | Theorems.hex_e5.hex_7d.Thm_DynPrincipalAgent_HJB_eq_9_5
-- name    : DynPrincipalAgent.HJB.eq_9_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:59:31.198305+00:00
-- url     : https://prove2.me/theorems/e57d347e-9dde-5fd0-b0f5-2883d9f2462f
-- title:
--   (9.5): $u^S_0(\theta;t,R^\theta_t)-c^P_t\le u^S_0(\theta;t,\underline L^\theta_t)$
-- statement:
--   Let Assumptions 2.2 and 3.1 hold, fix a type $\theta$, and assume that $s\mapsto I^h(\theta;s,0)$ is Borel measurable on $[0,\infty)$. Let
--   $$
--   u^S_0(\theta;t,x)=\sup_{(\eta,Z)\in\mathcal A^\theta_{t,x}}\mathbb E^{\mathbb P^{\theta,Z}}\Big[\int_t^T\big(I^h(\theta;s,Z_s)-\eta_s\big)\,ds\Big]
--   $$
--   be the principal's value for committed contracts (7.1). Then for every $0\le t<T$,
--   $$
--   u^S_0\big(\theta;t,R^\theta_t\big)-c^P_t\ \le\ u^S_0\big(\theta;t,\underline L^\theta_t\big),
--   $$
--   where $R^\theta$ is the agent's individual reservation, $c^P\ge0$ is the principal's cost of hiring a new agent, and $\underline L^\theta_t=R^\theta_t-c^\theta_t$ is the lower barrier.
--
--   This is inequality (9.5) in the proof of Proposition 7.4. In the single-type market $\Theta=\{\theta_0\}$, replacing a quitting agent by a new one of the same type never pays off: the principal loses the costs $c^{\theta_0}$ and $c^P$. Consequently $u^S_1\le u^S_0$, see (9.4).
--
--   **Formalization Note** Both values are written as `sSup` of the set of rewards of admissible pairs together with a version $I$ of the Itô integral, exactly as in the published `theorem_7_1_monotone`. The measurability hypothesis is needed there to guarantee nonemptiness of the value set at $R^\theta_t$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, proof of Proposition 7.4, p. 47, (9.5): "Note that R^{θ0}_{τ1} > R^{θ0}_{τ1} − c^{θ0}_{τ1} = L^{θ0}_{τ1} and u0 is decreasing in x, then u^S_0(θ0; τ1, R^{θ0}_{τ1}) − c^P_{τ1} ≤ u^S_0(θ0; τ1, L^{θ0}_{τ1})"; u^S_0 from (7.1), p. 34; L from (3.1).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem eq_9_5 {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) (h31 : M.A31) {Ω : Type} [MeasurableSpace Ω]
    (S : Setting Ω) (hIh : Measurable fun s : ℝ => M.Ih θ s 0) (t : ℝ≥0) (ht : t < M.T) :
    sSup {v : ℝ | ∃ η Z I : ℝ≥0 → Ω → ℝ, M.InA S θ t (M.R θ t) η Z ∧
        IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I ∧
        v = ∫ ω, (∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
          ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)} - M.cP t ≤
    sSup {v : ℝ | ∃ η Z I : ℝ≥0 → Ω → ℝ, M.InA S θ t (M.Lund θ t) η Z ∧
        IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I ∧
        v = ∫ ω, (∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
          ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)} := by sorry
end DynPrincipalAgent.HJB
