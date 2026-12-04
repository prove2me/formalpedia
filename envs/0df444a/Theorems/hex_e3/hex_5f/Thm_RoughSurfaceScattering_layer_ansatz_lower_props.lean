-- Prove2me | Theorems.hex_e3.hex_5f.Thm_RoughSurfaceScattering_layer_ansatz_lower_props
-- name    : RoughSurfaceScattering.layer_ansatz_lower_props
-- status  : Open
-- author  : @もち
-- created : 2026-12-03T14:22:26.590241+00:00
-- url     : https://prove2.me/theorems/e35f1a48-e5e7-5c6d-b60a-8c1dce914f49
-- title:
--   Regularity, boundedness and DPRC of the lower layer ansatz
-- statement:
--   Let $f\in BC^{1,1}$, $k_->0$, $\mu>0$, $0<\alpha<1$, $h_+>\sup f$, $\varphi\in BC^{1,\alpha}(\Gamma)$, $\psi\in BC^{0,\alpha}(\Gamma)$, and let $u_-=\mu^{-1}(\mathcal D^-\varphi+\mathcal S^-\psi)$ in $D^-$ (Green's function $G_{k_-}^{-(I)}(\cdot,\cdot;h_+)$), with boundary values $u_-(s,f(s))=\mu^{-1}\big((\mathcal D^-\varphi+\mathcal S^-\psi)(s,f(s))-\varphi(s)/2\big)$ on $\Gamma$, i.e. its trace from $D^-$. Then there are $h<\inf f$ and a continuous gradient field $Du_-$ such that:
--   - $u_-\in C^2(D^-)$ and $\Delta u_-+k_-^2u_-=0$ in $D^-$;
--   - $u_-\in BC^1(\overline{D^-}\setminus U_h^-)$ with gradient $Du_-$;
--   - $u_-$ is bounded in $D^-$;
--   - $u_-$ satisfies the DPRC.
--
--   *Proof (paper).* As for the upper field, with $G^{-(I)}$ and the jump relation (4.19) from $D^-$.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Section 4: layer ansatz (4.15) for the TSP, Lemma 4.1 ([42, Lemma 4.4]) and the jump relations (4.19)-(4.20) of [42, Lemma 4.1] (Zhang & Chandler-Wilde).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Section 4 (Lemma 4.1 and the jump relations (4.19)): the lower field of the layer ansatz,
`u₋ = μ⁻¹(𝒟⁻φ + 𝒮⁻ψ)` in `D^-`, extended to `Γ` by its trace `μ⁻¹(𝒟⁻φ + 𝒮⁻ψ - φ/2)`, is `C²` and
solves the Helmholtz equation in `D^-`, is `BC¹` on a strip `closure(D^-) \ U_h^-`, is bounded,
and satisfies the DPRC. -/
theorem layer_ansatz_lower_props (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (km μ : ℝ) (hkm : 0 < km)
    (hμ : 0 < μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hp : ℝ) (hhp : fsup f < hp)
    (φ ψ : ℝ → ℂ) (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) :
    ∃ h : ℝ, h < finf f ∧ ∃ Dum : R2 → (R2 →L[ℝ] ℂ),
      ContDiffOn ℝ 2 (fun x => (μ : ℂ)⁻¹ * (doubleLayer f km hp (-1) φ x +
        singleLayer f km hp (-1) ψ x + (if x 1 < f (x 0) then 0 else -(φ (x 0) / 2)))) (Dminus f) ∧
      IsBC1On (stripMinus f h) (fun x => (μ : ℂ)⁻¹ * (doubleLayer f km hp (-1) φ x +
        singleLayer f km hp (-1) ψ x + (if x 1 < f (x 0) then 0 else -(φ (x 0) / 2)))) Dum ∧
      IsHelmholtzOn (Dminus f) km (fun x => (μ : ℂ)⁻¹ * (doubleLayer f km hp (-1) φ x +
        singleLayer f km hp (-1) ψ x + (if x 1 < f (x 0) then 0 else -(φ (x 0) / 2)))) ∧
      (∃ C : ℝ, ∀ x ∈ Dminus f, ‖(μ : ℂ)⁻¹ * (doubleLayer f km hp (-1) φ x +
        singleLayer f km hp (-1) ψ x + (if x 1 < f (x 0) then 0 else -(φ (x 0) / 2)))‖ ≤ C) ∧
      IsDPRC (Dminus f) km (fun x => (μ : ℂ)⁻¹ * (doubleLayer f km hp (-1) φ x +
        singleLayer f km hp (-1) ψ x + (if x 1 < f (x 0) then 0 else -(φ (x 0) / 2)))) := by
  sorry

end RoughSurfaceScattering
