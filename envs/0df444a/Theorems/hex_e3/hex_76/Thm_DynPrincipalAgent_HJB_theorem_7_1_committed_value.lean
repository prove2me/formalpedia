-- Prove2me | Theorems.hex_e3.hex_76.Thm_DynPrincipalAgent_HJB_theorem_7_1_committed_value
-- name    : DynPrincipalAgent.HJB.theorem_7_1_committed_value
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T16:07:59.272874+00:00
-- url     : https://prove2.me/theorems/e376ab0d-ae01-5521-ad90-36cc53dc06d4
-- title:
--   Theorem 7.1 (i): $V^{S,P}_0(\theta;t)=u^S_0(\theta;t,R^\theta_t)$
-- statement:
--   Let Assumption 2.2 hold, fix a type $\theta$, and assume that $s\mapsto I^h(\theta;s,0)$ is Borel measurable on $[0,\infty)$. Let
--   $$
--   u^S_0(\theta;t,x)=\sup_{(\eta,Z)\in\mathcal A^\theta_{t,x}}\mathbb E^{\mathbb P^{\theta,Z}}\Big[\int_t^T\big(I^h(\theta;s,Z_s)-\eta_s\big)\,ds\Big]
--   $$
--   be the principal's value for committed contracts (7.1), and let
--   $$
--   V^{S,P}_0(\theta;t)=\sup_{R^\theta_t\le x\le\overline L^\theta_t}u^S_0(\theta;t,x)
--   $$
--   be the principal's optimal utility over committed contracts that satisfy the agent's participation constraint $V^A_0\ge R^\theta_t$, written in forward form over the agent's promised utility $x$. Then for $0\le t<T$ with $R^\theta_t\le\overline L^\theta_t$ (condition (7.2)),
--   $$
--   V^{S,P}_0(\theta;t)=u^S_0\big(\theta;t,R^\theta_t\big).
--   $$
--
--   This is the consequence stated in Theorem 7.1 (i): since $u^S_0(\theta;t,\cdot)$ is decreasing, the principal optimally promises the agent exactly his reservation utility.
--
--   **Formalization Note** $u^S_0$ is written inline as `sSup` of the set of rewards of admissible pairs together with a version $I$ of the Itô integral, and $V^{S,P}_0$ as `sSup` of the image of $[R^\theta_t,\overline L^\theta_t]$ under $x\mapsto u^S_0(\theta;t,x)$. The measurability hypothesis is the one of the published `theorem_7_1_monotone`.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Theorem 7.1 (i), p. 34: "u^S_0(θ; t, ·) is decreasing in x ∈ (−∞, L̄^θ_t]. Consequently, V^{S,P}_0(θ; t) = u^S_0(θ; t, R^θ_t), provided R^θ_t ≤ L̄^θ_t (7.2)"; u^S_0 from (7.1); forward form as in (3.10), p. 15.

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem theorem_7_1_committed_value {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (hIh : Measurable fun s : ℝ => M.Ih θ s 0) (t : ℝ≥0) (ht : t < M.T)
    (hR : M.R θ t ≤ M.Lbar θ t) :
    sSup ((fun x : ℝ => sSup {v : ℝ | ∃ η Z I : ℝ≥0 → Ω → ℝ, M.InA S θ t x η Z ∧
        IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I ∧
        v = ∫ ω, (∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
          ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)}) '' Icc (M.R θ t) (M.Lbar θ t)) =
    sSup {v : ℝ | ∃ η Z I : ℝ≥0 → Ω → ℝ, M.InA S θ t (M.R θ t) η Z ∧
        IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I ∧
        v = ∫ ω, (∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
          ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)} := by sorry
end DynPrincipalAgent.HJB
