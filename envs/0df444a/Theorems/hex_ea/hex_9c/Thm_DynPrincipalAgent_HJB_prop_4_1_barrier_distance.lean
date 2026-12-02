-- Prove2me | Theorems.hex_ea.hex_9c.Thm_DynPrincipalAgent_HJB_prop_4_1_barrier_distance
-- name    : DynPrincipalAgent.HJB.prop_4_1_barrier_distance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:34:23.421457+00:00
-- url     : https://prove2.me/theorems/ea9cb38b-a6cb-58de-824a-2b95a2d5dbf8
-- title:
--   Prop. 4.1 (proof): $\mathcal X_s-\underline L_s\ge x-\underline L_t+\int_t^sZ\,dB^{\theta,Z}-\Lambda_1(s-t)$
-- statement:
--   Let Assumptions 2.2 and 3.1 hold, let $\theta$ be a type, and let $t\le s\le T$. Fix a path $\omega$ along which $\eta_r\le C_0$ for $r\in[t,s]$ and both $r\mapsto f(\theta;r,\eta_r)+H(\theta;r,Z_r)$ and $r\mapsto Z_rI^h(\theta;r,Z_r)$ are integrable on $[t,s]$. Let
--   $$\mathcal X_s=x-\int_t^s\big[f(\theta;r,\eta_r)+H(\theta;r,Z_r)\big]dr+(J_s-J_t)$$
--   be the forward process (2.14), where $J=\int Z\,dB$. Then
--   $$\mathcal X_s-\underline L^\theta_s\ge x-\underline L^\theta_t+\Big(J_s-J_t-\int_t^sZ_rI^h(\theta;r,Z_r)\,dr\Big)-\Lambda_1(s-t).$$
--
--   The bracket is $\int_t^sZ_r\,dB^{\theta,Z}_r$, the stochastic integral against the Brownian motion $B^{\theta,Z}=B-\int I^h(\theta;\cdot,Z)\,dr$ under the agent's optimal measure $\mathbb P^{\theta,Z}$. This is the pathwise estimate on p. 21 in the proof of Proposition 4.1 (monotonicity of $u_1$ in $x$):
--   $$X^{\theta;0,x,\eta^n,Z^n}_s-\underline L^\theta_s\ge x+\int_0^sZ_r\,dB^{\theta,Z}_r-\underline L^\theta_0-\Lambda_1t_n .$$
--   It holds because $f<0$ and $\tilde H\le0$, so the drift $f+H=f+\tilde H+ZI^h$ is at most $ZI^h$, and because $\underline L^\theta$ is $\Lambda_1$-Lipschitz.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, proof of Proposition 4.1, p. 21 ("Recall (2.14) and note that f < 0, H̃ ≤ 0. Then, by Assumption 3.1 (iii) we have X^{θ;0,x,ηn,Zn}_s − L^θ_s ≥ x + ∫_0^s Z_r dB^{θ,Z}_r − L^θ_0 − Λ1 t_n").

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace DynPrincipalAgent.HJB
theorem prop_4_1_barrier_distance {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) {Ω : Type} (hM : M.A22) (h31 : M.A31)
    (θ : Θ) (t s : ℝ≥0) (hts : t ≤ s) (hsT : s ≤ M.T) (x : ℝ) (η Z J : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hη : ∀ r : ℝ≥0, t ≤ r → r ≤ s → η r ω ≤ M.C₀)
    (hd : IntegrableOn (M.drift θ η Z ω) (Icc (t : ℝ) s))
    (hz : IntegrableOn (fun r : ℝ => Z r.toNNReal ω * M.Ih θ r (Z r.toNNReal ω)) (Icc (t : ℝ) s)) :
    x - M.Lund θ t + (J s ω - J t ω - ∫ r in Icc (t : ℝ) s, Z r.toNNReal ω * M.Ih θ r (Z r.toNNReal ω))
        - M.Λ₁ * ((s : ℝ) - t) ≤
      M.fwd θ t x η Z J s ω - M.Lund θ s := by sorry
end DynPrincipalAgent.HJB
