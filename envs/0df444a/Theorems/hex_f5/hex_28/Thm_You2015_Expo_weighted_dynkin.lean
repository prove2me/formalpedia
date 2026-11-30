-- Prove2me | Theorems.hex_f5.hex_28.Thm_You2015_Expo_weighted_dynkin
-- name    : You2015.Expo.weighted_dynkin
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:56:04.619651+00:00
-- url     : https://prove2.me/theorems/f52868ec-1162-46b3-bfdf-00b2a59fd442
-- title:
--   Generalized Itô inequality for $e^{\gamma t}U(x(t),r(t),t)$ under Assumptions 2.1–4.1
-- statement:
--   This is the generalized Itô (Dynkin) formula for the exponentially weighted Lyapunov function $e^{\gamma t}U(x(t),r(t),t)$ along a solution of the controlled hybrid SDE (2.1), combined with Assumption 3.1, the Lipschitz bound on the controller, and the upper bound $U \le c_2|x|^2$ of Assumption 4.1. It is the first display of the proof of Theorem 4.2 (the identity $\mathbb E[e^{\gamma t}V] = V(0) + \mathbb E\int_0^t e^{\gamma z}[\gamma V + \mathcal L V]\,dz$), restricted to the $U$-part of $V$.
--
--   Let Assumptions 2.1, 2.2, 3.1 and 4.1 hold, let $\tau>0$, and let $x$ be a solution of (2.1) with initial data $x_0, r_0$. Then for every $\gamma \ge 0$ and every $T \ge 0$,
--
--   $$
--   e^{\gamma T}\,\mathbb E\,U(x(T),r(T),T) + \lambda_2\int_0^T e^{\gamma v}\,\mathbb E|x(v)|^2\,dv
--   \le U(x_0,r_0,0) + \int_0^T e^{\gamma v}\Big(\gamma c_2\,\mathbb E|x(v)|^2 + \frac{K_3^2}{4\lambda_1}\,\mathbb E|x(v)-x(\delta_v)|^2\Big)dv .
--   $$
--
--   The pointwise estimate behind it is $\mathcal L U$ evaluated with the sampled control: $U_x[f+u(x(\delta_t))] = U_x[f+u(x(t))] + U_x[u(x(\delta_t))-u(x(t))]$, and $|U_x||u(x(\delta_t))-u(x(t))| \le \lambda_1|U_x|^2 + \frac{K_3^2}{4\lambda_1}|x(t)-x(\delta_t)|^2$ by Young's inequality, so that Assumption 3.1 leaves $-\lambda_2|x(t)|^2 + \frac{K_3^2}{4\lambda_1}|x(t)-x(\delta_t)|^2$; the weight contributes $\gamma e^{\gamma t}U \le \gamma c_2 e^{\gamma t}|x|^2$.
--
--   **Formalization Note** All expectations and time integrals are lower Lebesgue integrals in $[0,\infty]$, so the inequality is meaningful even if some terms are infinite.
-- source:
--   You, Liu, Lu, Mao, Qiu, SIAM J. Control Optim. 53(2) 2015, https://doi.org/10.1137/140985779, proof of Theorem 4.2 (first display, p. 918) with (3.17)-(3.18)

import Mathlib
import Definitions.hex_8c.hex_a8.Def_You2015_Shared_Basis
import Definitions.hex_05.hex_ad.Def_You2015_Shared_Ito
import Definitions.hex_3a.hex_4f.Def_You2015_Shared_Solution
import Definitions.hex_f8.hex_a6.Def_You2015_Expo_Assumptions

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace You2015.Expo

theorem weighted_dynkin
    {n m N : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) (hΓ : You2015.Shared.IsGenerator Γ)
    (f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n))
    (K₁ K₂ K₃ : ℝ) (h21 : Assumption21 f g K₁ K₂) (h22 : Assumption22 u K₃)
    (U Ut : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → ℝ)
    (Ux : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
    (Uxx : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
    (hU : C21 U Ut Ux Uxx) (lam₁ lam₂ : ℝ) (h31 : Assumption31 Γ f u g U Ut Ux Uxx lam₁ lam₂)
    (c₁ c₂ : ℝ) (h41 : Assumption41 U c₁ c₂)
    (τ : ℝ≥0) (hτ : 0 < τ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (r₀ : Fin N)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : You2015.Shared.HybridSetup P m N Γ r₀) (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (hx : You2015.Shared.SolvesSampledHybridSDE S f u g τ x₀ x)
    (γ : ℝ) (hγ : 0 ≤ γ) (T : ℝ≥0) :
    ENNReal.ofReal (Real.exp (γ * T)) * ∫⁻ ω, ENNReal.ofReal (U (x T ω) (S.r T ω) T) ∂P
      + ENNReal.ofReal lam₂ * ∫⁻ v in Set.Icc (0 : ℝ) T,
          ENNReal.ofReal (Real.exp (γ * v)) * ∫⁻ ω, ‖x v.toNNReal ω‖ₑ ^ 2 ∂P
    ≤ ENNReal.ofReal (U x₀ r₀ 0)
      + ∫⁻ v in Set.Icc (0 : ℝ) T, ENNReal.ofReal (Real.exp (γ * v)) *
          (ENNReal.ofReal (γ * c₂) * ∫⁻ ω, ‖x v.toNNReal ω‖ₑ ^ 2 ∂P
            + ENNReal.ofReal (K₃ ^ 2 / (4 * lam₁)) *
              ∫⁻ ω, ‖x v.toNNReal ω - x (You2015.Shared.delta τ v.toNNReal) ω‖ₑ ^ 2 ∂P) := by sorry

end You2015.Expo
