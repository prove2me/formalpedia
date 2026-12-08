-- Prove2me | Theorems.hex_f0.hex_31.Thm_DynPrincipalAgent_HJB_eq_4_17_path_bound_from
-- name    : DynPrincipalAgent.HJB.eq_4_17_path_bound_from
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T21:14:09.178383+00:00
-- url     : https://prove2.me/theorems/f031e5b2-239d-5ad4-b8fb-736ece570e96
-- title:
--   Pathwise inequality behind (4.17) from an intermediate time $u\le\tau$
-- statement:
--   Let Assumptions 2.2 and 3.1 hold, fix a type $\theta$, a time $t\le T$, and $(\eta,Z)\in\mathcal A^\theta_{t,x}$, with $J$ the continuous version of $\int Z\mathbf 1_{[t,T]}\,dB$. Let $X$ be the forward process (2.14), and let $\tau$ be the agent's quitting time (the first time $X$ reaches the lower barrier $\underline L^\theta$, or $T$). Write $\alpha=I^h(\theta;\cdot,Z)$ and
--
--   $$
--   N_u=J_u-J_t-\int_t^u\alpha_rZ_r\,dr\qquad\Big(=\int_t^uZ_r\,dB^{\theta,Z}_r\Big).
--   $$
--
--   Then almost surely, simultaneously for all times $u$ with $t\le u\le\tau$,
--
--   $$
--   \frac1{\Lambda_0}\mathbf 1_{\{\tau<T\}}+\big(N_\tau-N_u\big)\le\overline L^\theta_u-X_u .
--   $$
--
--   This is the pathwise inequality used in the proof of Proposition 4.2 (i) from the intermediate time $\hat\tau$ (where $\overline L^\theta_{\hat\tau}-X_{\hat\tau}=\delta$) to the quitting time. Taking conditional expectations, it gives $\mathbb P^{\theta,Z}_{\hat\tau}(\tau<T)\le\Lambda_0\delta$ in (4.17). The proof combines three facts:
--
--   1. the forward equation;
--   2. the nonnegativity of $f(\theta;r,C_0)-f(\theta;r,\eta_r)-\tilde H(\theta;r,Z_r)$;
--   3. the barrier gap $\overline L^\theta-\underline L^\theta\ge1/\Lambda_0$ (Assumption 3.1 (i)), together with $X_T=\overline L^\theta_T=0$.
--
--   **Formalization Note.** $\tau$ is the platform's `hitTime`. The almost-sure statement is uniform in $u$, so it can be evaluated at random times $u=\sigma(\omega)\le\tau(\omega)$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, Section 4.2, proof of Proposition 4.2 (i), the display preceding (4.17), p. 22 (from the random time τ̂ to τ: X_τ = L_τ 1{τ<T}, X_T = Lbar_T = 0, Assumption 3.1 (i)).

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
theorem eq_4_17_path_bound_from {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) (h31 : M.A31) {Ω : Type} [mΩ : MeasurableSpace Ω]
    (S : Setting Ω) (t : ℝ≥0) (htT : t ≤ M.T) (x : ℝ) (η Z J : ℝ≥0 → Ω → ℝ)
    (hA : M.InAWith S θ t x η Z J) :
    ∀ᵐ ω ∂S.P, ∀ u : ℝ≥0, t ≤ u → u ≤ M.hitTime θ t x η Z J ω →
      (if M.hitTime θ t x η Z J ω < M.T then 1 / M.Λ₀ else 0) +
      ((J (M.hitTime θ t x η Z J ω) ω - J t ω - ∫ r in Icc (t : ℝ) (M.hitTime θ t x η Z J ω),
        M.alpha (fun _ _ => θ) Z r.toNNReal ω * Z r.toNNReal ω) -
       (J u ω - J t ω - ∫ r in Icc (t : ℝ) u,
        M.alpha (fun _ _ => θ) Z r.toNNReal ω * Z r.toNNReal ω))
      ≤ M.Lbar θ u - M.fwd θ t x η Z J u ω := by sorry
end DynPrincipalAgent.HJB
