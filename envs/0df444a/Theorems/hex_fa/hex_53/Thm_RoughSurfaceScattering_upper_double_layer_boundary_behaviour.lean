-- Prove2me | Theorems.hex_fa.hex_53.Thm_RoughSurfaceScattering_upper_double_layer_boundary_behaviour
-- name    : RoughSurfaceScattering.upper_double_layer_boundary_behaviour
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T08:23:32.398324+00:00
-- url     : https://prove2.me/theorems/fa5394cd-61e1-56c9-953b-17181def8245
-- title:
--   Boundary behaviour of the upper impedance double-layer potential
-- statement:
--   Let $\Gamma=\{(s,f(s))\}$ with $f\in BC^{1,1}$, $k>0$, $0<\alpha<1$, and $a<\inf f$. Let $G=G^{+(I)}_k(\cdot,\cdot;a)$ be the impedance half-plane Green's function (`Gimp k a 1`). For $\varphi\in BC^{1,\alpha}(\Gamma)$, the double layer $\mathcal D\varphi(x)=\int_\Gamma\partial_{n'(y)}G(x,y)\varphi(y)\,ds(y)$ satisfies:
--   1. $\mathcal D\varphi\to\mathcal D\varphi|_\Gamma\pm\varphi/2$ from $D^\pm$;
--   2. $t\mapsto\mathcal D\varphi(t,f(t))$ is continuous;
--   3. $\mathcal D\varphi$ is differentiable in $D^+$;
--   4. $\nabla\mathcal D\varphi$ has continuous boundary values from $D^+$;
--   5. $\mathcal D\varphi$ and $\nabla\mathcal D\varphi$ are bounded on $D^+\cap\{x_2\le h\}$ for every $h>\sup f$.
--
--   *Proof sketch.*
--   - Near $\Gamma$, $G=\Phi_k+R$, where $R$ is smooth because the image point $y'_a$ lies at distance at least $2(\inf f-a)$ below $\Gamma$.
--   - For $\Phi_k$, the jump relation and the $C^{1,\alpha}$-regularity up to the boundary of the double layer with a $C^{1,\alpha}$ density are Colton–Kress Thms 2.13 and 2.23 (after localising with a cutoff).
--   - The far part is controlled by the $O((1+|x_1-y_1|)^{-3/2})$ decay of $\nabla_yG$ and $\nabla_x\nabla_yG$ (Chandler-Wilde–Ross–Zhang). This decay gives uniform convergence and hence the strip bounds.
-- source:
--   D. Colton and R. Kress, Integral Equation Methods in Scattering Theory (Wiley 1983), Thms 2.12, 2.13, 2.17 and Sec. 2.4 (Hölder regularity up to the boundary); S. N. Chandler-Wilde, C. R. Ross and B. Zhang, Scattering by infinite one-dimensional rough surfaces, Proc. R. Soc. Lond. A 455 (1999), Sec. 3 (kernel decay, extension to unbounded graphs); C. Wu and J. Yang, arXiv:2406.06129v2, Sec. 4.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem upper_double_layer_boundary_behaviour (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ)
    (hk : 0 < k) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (a : ℝ) (ha : ∀ t, a < f t) :
    a < finf f → ∀ φ : ℝ → ℂ, IsBC1AlphaGam f α φ →
      (∀ s : ℝ, Tendsto (fun x => doubleLayer f k a 1 φ x)
        (𝓝[Dplus f] (gpt f s)) (𝓝 (doubleLayer f k a 1 φ (gpt f s) + φ s / 2))) ∧
      (∀ s : ℝ, Tendsto (fun x => doubleLayer f k a 1 φ x)
        (𝓝[Dminus f] (gpt f s)) (𝓝 (doubleLayer f k a 1 φ (gpt f s) - φ s / 2))) ∧
      Continuous (fun t => doubleLayer f k a 1 φ (gpt f t)) ∧
      (∀ x ∈ Dplus f, DifferentiableAt ℝ (fun y => doubleLayer f k a 1 φ y) x) ∧
      (∃ g : ℝ → (R2 →L[ℝ] ℂ), Continuous g ∧ ∀ s : ℝ,
        Tendsto (fun x => fderiv ℝ (fun y => doubleLayer f k a 1 φ y) x)
          (𝓝[Dplus f] (gpt f s)) (𝓝 (g s))) ∧
      (∀ h : ℝ, fsup f < h → ∃ C : ℝ, ∀ x ∈ Dplus f, x 1 ≤ h →
        ‖doubleLayer f k a 1 φ x‖ ≤ C ∧
        ‖fderiv ℝ (fun y => doubleLayer f k a 1 φ y) x‖ ≤ C) := by
  sorry

end RoughSurfaceScattering
