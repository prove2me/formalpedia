-- Prove2me | Theorems.hex_db.hex_e4.Thm_RoughSurfaceScattering_Gimp_kernel_decay_c2
-- name    : RoughSurfaceScattering.Gimp_kernel_decay_c2
-- status  : Proved
-- author  : @もち
-- created : 2026-12-03T22:47:49.791163+00:00
-- url     : https://prove2.me/theorems/dbe4a1d8-e228-5e00-aab4-23574f1b40a5
-- title:
--   Uniform decay of the impedance Green's function and its derivatives away from the interface
-- statement:
--   Let $f\in BC^{1,1}$, $k>0$, $\sigma\in\{1,-1\}$ and $a\in\mathbb R$ with $\sigma(f(t)-a)>0$ for all $t$, i.e. $\Gamma\subset U_a^{\pm}$. Let $G=G_k^{\pm(I)}(\cdot,\cdot;a)$ (with $\pm=\sigma$), $y_t=(t,f(t))$ and $n'(t)$ the upward unit normal. Let $x_0$ satisfy $\sigma(x_{0,2}-a)>0$ and $x_0\notin\Gamma$.
--
--   Then there are $r>0$ and $C$ such that for all $x\in B_r(x_0)$ and $t\in\mathbb R$, with $w(t)=(1+|x_{0,1}-t|)^{-3/2}$:
--   $$|G(x,y_t)|,\ \|\nabla_xG(x,y_t)\|,\ \|\nabla_x^2G(x,y_t)\|\ \le Cw(t),$$
--   and the same three bounds hold for $\partial_{n'(t)}G(x,\cdot)(y_t)$.
--
--   *Proof (paper/[42]).*
--   - Choose $r$ so that $\overline{B_{2r}(x_0)}$ stays at positive distance from $\Gamma$ and inside $U_a^\pm$.
--   - For $|x_1-t|$ bounded, all quantities are continuous on a compact set with $x\ne y_t$, hence bounded.
--   - For $|x_1-t|\to\infty$, (2.6) and its analogues for derivatives (Chandler-Wilde's estimates for the impedance half-plane Green's function, [42]) give the decay $|x_1-t|^{-3/2}$, uniformly for $x$ in a bounded set at positive distance from $\Gamma$.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 2: impedance Green's function G^{(I)}_k(x, y; a) (2.8) and the bounds (2.6) (from Chandler-Wilde [42] / Zhang & Chandler-Wilde).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- (2.6) and [42]: away from `Γ`, the impedance Green's function `G_k^{±(I)}(x, y; a)` with
`y = (t, f(t)) ∈ Γ` and its normal derivative `∂G/∂n'(y)`, together with their first and
second `x`-derivatives, decay like `(1 + |x₁ - t|)^{-3/2}` uniformly for `x` near `x₀`. -/
theorem Gimp_kernel_decay_c2 (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (a σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (haf : ∀ t, 0 < σ * (f t - a))
    (x0 : R2) (hx0 : 0 < σ * (x0 1 - a)) (hΓ : x0 1 ≠ f (x0 0)) :
    ∃ r > (0 : ℝ), ∃ C : ℝ, ∀ x ∈ Metric.ball x0 r, ∀ t : ℝ,
      (‖Gimp k a σ x (gpt f t)‖ ≤ C * (1 + |x0 0 - t|) ^ (-(3 / 2 : ℝ)) ∧
        ‖fderiv ℝ (fun x' => Gimp k a σ x' (gpt f t)) x‖ ≤
          C * (1 + |x0 0 - t|) ^ (-(3 / 2 : ℝ)) ∧
        ‖fderiv ℝ (fun x'' => fderiv ℝ (fun x' => Gimp k a σ x' (gpt f t)) x'') x‖ ≤
          C * (1 + |x0 0 - t|) ^ (-(3 / 2 : ℝ))) ∧
      (‖fderiv ℝ (fun y => Gimp k a σ x y) (gpt f t) (normalUp f t)‖ ≤
          C * (1 + |x0 0 - t|) ^ (-(3 / 2 : ℝ)) ∧
        ‖fderiv ℝ (fun x' => fderiv ℝ (fun y => Gimp k a σ x' y) (gpt f t) (normalUp f t)) x‖ ≤
          C * (1 + |x0 0 - t|) ^ (-(3 / 2 : ℝ)) ∧
        ‖fderiv ℝ (fun x'' => fderiv ℝ
            (fun x' => fderiv ℝ (fun y => Gimp k a σ x' y) (gpt f t) (normalUp f t)) x'') x‖ ≤
          C * (1 + |x0 0 - t|) ^ (-(3 / 2 : ℝ))) := by
  sorry

end RoughSurfaceScattering
