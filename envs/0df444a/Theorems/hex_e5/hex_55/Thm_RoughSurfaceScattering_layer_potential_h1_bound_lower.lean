-- Prove2me | Theorems.hex_e5.hex_55.Thm_RoughSurfaceScattering_layer_potential_h1_bound_lower
-- name    : RoughSurfaceScattering.layer_potential_h1_bound_lower
-- status  : Proved
-- author  : @もち
-- created : 2026-12-03T13:46:57.159236+00:00
-- url     : https://prove2.me/theorems/e555c6e7-1e60-5800-9da0-5739182e287c
-- title:
--   H1 bound for the lower layer potentials on bounded subdomains (Lemma 4.1)
-- statement:
--   Let $f\in BC^{1,1}$, $k>0$, $\mu>0$, $0<\alpha<1$, $h_+>\sup f$, and let $D_0\subseteq D^-$ be bounded and open. There is $C$ such that for all $\varphi\in BC^{1,\alpha}(\Gamma)$, $\psi\in BC^{0,\alpha}(\Gamma)$,
--   $$\big\|\mu^{-1}(\mathcal D^-\varphi+\mathcal S^-\psi)\big\|_{H^1(D_0)}\le C\big(\|\varphi\|_{1,\alpha,\Gamma}+\|\psi\|_{0,\alpha,\Gamma}\big),$$
--   where $\mathcal D^-,\mathcal S^-$ use the impedance Green's function $G_k^{-(I)}(\cdot,\cdot;h_+)$.
--   *Proof (paper).* By Lemma 4.1 ([42, Lemma 4.4]) the potentials are $BC^1$ up to $\Gamma$ on bounded sets, with $BC^1$ norm bounded linearly by the Hölder norms of the densities; integrate over the bounded set $D_0$.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Lemma 4.1 ([42, Lemma 4.4]: layer potentials with BC^{1,α}×BC^{0,α} densities are BC^1 up to Γ on bounded sets) and kernel bounds (2.6).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Lemma 4.1 ([42, Lemma 4.4]) with the kernel bounds (2.6): for a bounded open `D₀ ⊆ D^-`, the
lower layer potential `μ⁻¹(𝒟⁻φ + 𝒮⁻ψ)` (wavenumber `k > 0`, reflection height `h₊ > sup f`) is
`BC¹` up to `Γ` on bounded sets, so its `H¹(D₀)` norm is bounded by `C(‖φ‖_{1,α} + ‖ψ‖_{0,α})`. -/
theorem layer_potential_h1_bound_lower (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k μ : ℝ) (hk : 0 < k)
    (hμ : 0 < μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hp : ℝ) (hhp : fsup f < hp)
    (D0 : Set R2) (hD0 : IsOpen D0) (hb : Bornology.IsBounded D0) (hsub : D0 ⊆ Dminus f) :
    ∃ C : ℝ, ∀ φ ψ : ℝ → ℂ, IsBC1AlphaGam f α φ → IsBC0AlphaGam f α ψ →
      h1Norm D0 (fun x => (μ : ℂ)⁻¹ * (doubleLayer f k hp (-1) φ x + singleLayer f k hp (-1) ψ x)) ≤
        ENNReal.ofReal (C * (holderNorm1 f α φ + holderNorm0 f α ψ)) := by
  sorry

end RoughSurfaceScattering
