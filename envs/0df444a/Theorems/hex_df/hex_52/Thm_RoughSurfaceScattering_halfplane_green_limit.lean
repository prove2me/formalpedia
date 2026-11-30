-- Prove2me | Theorems.hex_df.hex_52.Thm_RoughSurfaceScattering_halfplane_green_limit
-- name    : RoughSurfaceScattering.halfplane_green_limit
-- status  : Proved
-- author  : @もち
-- created : 2026-11-27T14:04:50.306479+00:00
-- url     : https://prove2.me/theorems/df5272a9-fa88-4135-8ab1-74e168d3dcf9
-- title:
--   Half-plane Green representation, truncated-line limit form
-- statement:
--   Let $v$ be $C^2$ and solve $\Delta v+k^2v=0$ in $\{x_2<z_2\}$, with $|v|,|\nabla v|=O(r^{-1/2})$ and the Sommerfeld bound $|\partial_rv-ikv|=O(r^{-3/2})$ (with $r=|x-z|$) below $\Gamma_h$, $h<z_2$. Then for $x\in U_h^-$:
--   $$v(x)=-2\lim_{R\to\infty}\int_{-R}^{R}\frac{\partial\Phi_k(x,y)}{\partial y_2}\Big|_{y=(t,h)}v(t,h)\,dt .$$
--   *Proof idea.* Apply Green's second identity in the half-disc $\{y_2<h,\ |y-x|<R\}$ minus a small disc around $x$, with the Dirichlet Green function $G(x,y)=\Phi_k(x,y)-\Phi_k(x,y')$, where $y'$ is the reflection in $\Gamma_h$. On $\Gamma_h$, $G=0$ and $\partial_{n}G=2\partial_{y_2}\Phi_k$. The small circle yields $v(x)$. On the arc, write $v\partial_rG-G\partial_rv=v(\partial_rG-ikG)-G(\partial_rv-ikv)$; this is $O(R^{-2})$ times a length $O(R)$, so it tends to $0$.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Lemma 2.4 (from [22], Chandler-Wilde & Zhang) and Remark 2.5: radiating solutions satisfy the DPRC with φ = v|Γ_h.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

theorem halfplane_green_limit (k : ℝ) (hk : 0 < k) (h : ℝ) (z : R2) (hz : h < z 1)
    (v : R2 → ℂ) (hv : ContDiffOn ℝ 2 v {x | x 1 < z 1})
    (hH : IsHelmholtzOn {x | x 1 < z 1} k v)
    (hdec : ∃ C : ℝ, ∀ x : R2, x 1 ≤ h → 1 ≤ ‖x - z‖ →
      ‖v x‖ ≤ C * ‖x - z‖ ^ (-(1 / 2 : ℝ)) ∧
      ‖fderiv ℝ v x‖ ≤ C * ‖x - z‖ ^ (-(1 / 2 : ℝ)) ∧
      ‖fderiv ℝ v x (‖x - z‖⁻¹ • (x - z)) - Complex.I * k * v x‖ ≤ C * ‖x - z‖ ^ (-(3 / 2 : ℝ))) :
    ∀ x ∈ Uminus h, Filter.Tendsto (fun R : ℝ => -2 * ∫ t in (-R)..R, dPhi_dy2 k x (pt t h) * v (pt t h))
      Filter.atTop (nhds (v x)) := by sorry

end RoughSurfaceScattering
