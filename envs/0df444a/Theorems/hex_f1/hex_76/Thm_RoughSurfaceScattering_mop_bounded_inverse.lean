-- Prove2me | Theorems.hex_f1.hex_76.Thm_RoughSurfaceScattering_mop_bounded_inverse
-- name    : RoughSurfaceScattering.mop_bounded_inverse
-- status  : Open
-- author  : @もち
-- created : 2026-12-03T13:43:27.866148+00:00
-- url     : https://prove2.me/theorems/f176830c-1689-553e-acba-dd1efc3b41ac
-- title:
--   Bounded inverse of the boundary integral operator M (Theorem 4.3)
-- statement:
--   Under (2.2), for $0<\alpha<1$, $h_-<\inf f$, $h_+>\sup f$, there is $C$ such that for all $(g_1,g_2)\in BC^{1,\alpha}(\Gamma)\times BC^{0,\alpha}(\Gamma)$ the equation $M(\varphi,\psi)=(g_1,g_2)$ has a solution $(\varphi,\psi)\in BC^{1,\alpha}(\Gamma)\times BC^{0,\alpha}(\Gamma)$ with
--   $$\|\varphi\|_{\infty}+\|\psi\|_{\infty}\le C\big(\|g_1\|_{1,\alpha,\Gamma}+\|g_2\|_{0,\alpha,\Gamma}\big).$$
--   *Proof (paper).* $M$ is injective (Theorem 4.2) and, by [42, Section 4.3], injectivity implies bounded invertibility on $BC^{1,\alpha}\times BC^{0,\alpha}$; the sup norms are dominated by the Hölder norms.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Theorem 4.3 (M is boundedly invertible on BC^{1,α}(Γ)×BC^{0,α}(Γ)), with Theorem 4.2 and [42, Section 4.3].

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Theorem 4.3 (with Theorem 4.2 and [42, Section 4.3]): the operator `M` is boundedly invertible
on `BC^{1,α}(Γ) × BC^{0,α}(Γ)`; in particular every data pair `(g₁, g₂)` has a solution
`(φ, ψ)` of `M(φ, ψ) = (g₁, g₂)` whose sup norms are bounded by `C(‖g₁‖_{1,α} + ‖g₂‖_{0,α})`. -/
theorem mop_bounded_inverse (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ)
    (hpar : ParamCond kp km μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm hp : ℝ)
    (hhm : hm < finf f) (hhp : fsup f < hp) :
    ∃ C : ℝ, ∀ g1 g2 : ℝ → ℂ, IsBC1AlphaGam f α g1 → IsBC0AlphaGam f α g2 →
      ∃ φ ψ : ℝ → ℂ, IsBC1AlphaGam f α φ ∧ IsBC0AlphaGam f α ψ ∧
        Mop f kp km μ hm hp φ ψ = (g1, g2) ∧
        supNormGam φ + supNormGam ψ ≤ C * (holderNorm1 f α g1 + holderNorm0 f α g2) := by
  sorry

end RoughSurfaceScattering
