-- Prove2me | Theorems.hex_eb.hex_57.Thm_RoughSurfaceScattering_dipole_h1_core_phi0
-- name    : RoughSurfaceScattering.dipole_h1_core_phi0
-- status  : Open
-- author  : @もち
-- created : 2026-12-03T14:47:01.974194+00:00
-- url     : https://prove2.me/theorems/eb57f66a-a55c-5432-a836-d35befe89998
-- title:
--   Theorem 5.3: H^1 bound for the hypersingular point source with the Laplace dipole
-- statement:
--   Let the scatterer $(\Gamma,k_-,k_+,\mu)$ satisfy the conditions of Theorem 4.3, $f\in BC^{1,1}\cap C^{2,\lambda}$, $x_0=(s_0,f(s_0))$, $n_0=n(x_0)$, $x_j=x_0-\frac\delta jn_0$, $y_j=x_0+\frac\delta jn_0$. There is $\delta_0>0$ such that the following holds for $0<\delta<\delta_0$ and every bounded $C^{2,\lambda}$ domain $D_0$ with $B_{2\delta}(x_0)\cap D^-\subseteq D_0\subseteq D^-$. For solutions $(\tilde u_+^{(j)},\tilde u_-^{(j)})$ of the TSP with the incident field $\nabla_x\Phi_{k_+}(x,x_j)\cdot n_0$, there is $C$ with
--   $$\Big\|\tilde u_-^{(j)}-\frac2{\mu+1}\nabla_x\Phi_0(\cdot,x_j)\cdot n_0-v_j\Big\|_{H^1(D_0)}\le C\qquad(j\ge1),$$
--   where $v_j(x)=\frac{2\mu(1-\mu)}{(\mu+1)^2}\int_{\partial D_0}\frac{\partial\Phi_0(x,y)}{\partial\nu(y)}\big(\nabla\Phi_0(y,x_j)+\nabla\Phi_0(y,y_j)\big)\cdot n_0\,ds(y)$.
--   *Proof (paper).* The pair $\big(\tilde u_+^{(j)}+\frac{1-\mu}{1+\mu}\nabla\Phi_{k_+}(\cdot,y_j)\cdot n_0,\ \tilde u_-^{(j)}-\frac2{\mu+1}\nabla\Phi_{k_-}(\cdot,x_j)\cdot n_0\big)$ solves the TSP with data $\tilde g_j+\hat g_j$. Here $\hat g_j$ is uniformly bounded and $\tilde g_j$ is controlled by Lemma 5.1; one then argues as in Theorem 5.2.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Theorem 5.3, p. 21 (the estimate with the Laplace dipole grad_x Phi_0(x, x_j) . n(x_0)); proof: reduction to the TSP with data tilde g_j + hat g_j and the argument of Theorem 5.2.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Theorem 5.3 as stated in the paper (p. 21): the `H¹(D₀)` bound for
`ũ₋^{(j)} - 2/(μ+1) ∇Φ₀(·,x_j)·n(x₀) - v_j`, with the Laplace dipole `∇Φ₀`. -/
theorem dipole_h1_core_phi0 (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f)
    (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hf2 : IsC2Lambda lam f)
    (kp km μ : ℝ) (hpar : ParamCond kp km μ) (s0 : ℝ) :
    ∃ δ0 > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < δ0 →
      ∀ D0 : Set R2, IsC2LambdaDomain lam D0 →
        Metric.ball (gpt f s0) (2 * δ) ∩ Dminus f ⊆ D0 → D0 ⊆ Dminus f →
        ∀ u : ℕ → (R2 → ℂ) × (R2 → ℂ),
          (∀ j : ℕ, 1 ≤ j → IsTSPSolution f kp km μ
            (incData f (dipoleSource kp (gpt f s0 - (δ / (j : ℝ)) • normal f s0) (normal f s0))).1
            (incData f (dipoleSource kp (gpt f s0 - (δ / (j : ℝ)) • normal f s0) (normal f s0))).2
            (u j).1 (u j).2) →
          ∃ C : ℝ, ∀ j : ℕ, 1 ≤ j →
            h1Norm D0 (fun x => (u j).2 x - ((2 / (μ + 1) : ℝ) : ℂ) *
                dipoleSource 0 (gpt f s0 - (δ / (j : ℝ)) • normal f s0) (normal f s0) x -
                vCorr μ D0 (normal f s0) (gpt f s0 - (δ / (j : ℝ)) • normal f s0)
                  (gpt f s0 + (δ / (j : ℝ)) • normal f s0) x) ≤ ENNReal.ofReal C := by sorry

end RoughSurfaceScattering
