-- Prove2me | Theorems.hex_e3.hex_b7.Thm_FiniteEnergyPlane_liouville_flow_fderiv_eq
-- name    : FiniteEnergyPlane.liouville_flow_fderiv_eq
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-05T10:05:37.217762+00:00
-- url     : https://prove2.me/theorems/e3b7801d-e0b2-50e2-b1e6-a8ed9af1b58f
-- title:
--   Invariance of the Liouville form on ker dH under an H-preserving flow
-- statement:
--   On $V=\mathbb{R}^{2n+2}$ let $\omega_0$ be the standard symplectic form and $\lambda_0(x)v=\tfrac12\omega_0(x,v)$ the Liouville form. Let $H:V\to\mathbb{R}$ be differentiable, $S=H^{-1}(1)$, and let $X$ be a $C^\infty$ vector field with a jointly $C^\infty$ flow $\Phi$: $\Phi_0=\mathrm{id}$ and $\frac{d}{dt}\Phi_t(x)=X(\Phi_t(x))$. Assume
--
--   1. $H\circ\Phi_t=H$ for all $t$;
--   2. every point of $S$ has a neighbourhood on which $\lambda_0(X)=1$;
--   3. for $y\in S$ and $w\in\ker dH(y)$, $\omega_0(X(y),w)=0$.
--
--   Then for $x\in S$, $v\in\ker dH(x)$ and every $t$,
--   $$\lambda_0(\Phi_t(x))\big(D\Phi_t(x)\,v\big)=\lambda_0(x)\,v .$$
--
--   So such a flow preserves $\lambda_0$ on $TS$. It applies in particular to a flow that agrees with the Reeb flow of $\lambda_0|_S$ near $S$.
--
--   **Formalization Note** $\lambda_0$ is `liouville`, $\omega_0$ is `omega0`, $S$ is `energySurface H`, and $D\Phi_t(x)$ is `fderiv ℝ (Φ t) x`. Hypothesis 2 is stated with `∀ᶠ z in 𝓝 y`.
-- source:
--   U. Hryniewicz, Systems of global surfaces of section for dynamically convex Reeb flows on the 3-sphere, J. Symplectic Geom. 12 (2014), 791–862, arXiv:1105.2077, § 2.1 and Lemma 3.5

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open Filter Topology
open scoped ContDiff

/-- Invariance of `λ₀` on `ker dH` under a flow that preserves `H`. Let `Φ` be the jointly smooth
flow of a smooth vector field `X` on `V n` with `Φ 0 = id` and `H ∘ Φₜ = H`. Suppose that near
every point of `S = H⁻¹(1)` one has `λ₀(X) = 1`, and that at every `y ∈ S`, `ω₀(X(y), w) = 0` for
all `w ∈ ker dH(y)`. Then for `x ∈ S` and `v ∈ ker dH(x)`,
`λ₀(Φₜ x)(DΦₜ(x) v) = λ₀(x) v` for every `t`. -/
theorem liouville_flow_fderiv_eq {n : ℕ} (H : V n → ℝ) (hH : Differentiable ℝ H)
    (X : V n → V n) (hX : ContDiff ℝ ∞ X) (Φ : ℝ → V n → V n)
    (hΦ : ContDiff ℝ ∞ (fun p : ℝ × V n => Φ p.1 p.2)) (hΦ0 : ∀ x, Φ 0 x = x)
    (hflow : ∀ t x, HasDerivAt (fun s => Φ s x) (X (Φ t x)) t)
    (hHΦ : ∀ t x, H (Φ t x) = H x)
    (hlam : ∀ y ∈ energySurface H, ∀ᶠ z in 𝓝 y, liouville z (X z) = 1)
    (hom : ∀ y ∈ energySurface H, ∀ w, fderiv ℝ H y w = 0 → omega0 (X y) w = 0) :
    ∀ t, ∀ x ∈ energySurface H, ∀ v, fderiv ℝ H x v = 0 →
      liouville (Φ t x) (fderiv ℝ (Φ t) x v) = liouville x v := by
  sorry

end FiniteEnergyPlane
