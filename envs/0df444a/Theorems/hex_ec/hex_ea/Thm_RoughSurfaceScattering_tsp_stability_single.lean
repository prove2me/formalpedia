-- Prove2me | Theorems.hex_ec.hex_ea.Thm_RoughSurfaceScattering_tsp_stability_single
-- name    : RoughSurfaceScattering.tsp_stability_single
-- status  : Open
-- author  : @もち
-- created : 2026-12-03T06:19:03.944023+00:00
-- url     : https://prove2.me/theorems/eceaf550-b7f1-512a-b044-23224a747725
-- title:
--   H¹ stability of the transmission problem in terms of the data (Theorem 4.3)
-- statement:
--   Under (2.2), for a bounded open $D_0\subseteq D^-$ there is $C$ such that every solution $(z_+,z_-)$ of the TSP with data $(d_1,d_2)\in BC^{1,\alpha}(\Gamma)\times BC^{0,\alpha}(\Gamma)$ satisfies
--   $$\|z_-\|_{H^1(D_0)}\le C\big(\|d_1\|_{1,\alpha,\Gamma}+\|d_2\|_{0,\alpha,\Gamma}\big).$$
--   Here a TSP solution is as in `IsTSPSolution`, except that the growth condition is required only for $|x_2|\ge1$.
--   *Proof (paper).* By Theorem 3.3 the solution is unique, so it equals the layer-potential solution (4.1)-(4.2) with density $\chi=M^{-1}(d_1,d_2)$. The operator $M$ is boundedly invertible on $BC^{1,\alpha}\times BC^{0,\alpha}$ (Section 4, [42]). The potentials and their gradients are bounded on the strip containing $D_0$ by $C\|\chi\|$ (Lemma 4.1 and the kernel bounds (2.6)), and $D_0$ is bounded.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Theorem 4.3 (existence and stability of the TSP solution via (4.1)-(4.3)) and Lemma 4.1; see also [42] (Lai-Li-Zhang type estimates for the impedance Green's function).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

/-- Theorem 4.3 of the paper, stability part: the lower field of a solution of the TSP with data
`(d₁, d₂) ∈ BC^{1,α}(Γ) × BC^{0,α}(Γ)` is bounded in `H¹(D₀)` by the data, for bounded `D₀ ⊆ D⁻`.
The growth condition is required only for `|x₂| ≥ 1`. -/
theorem tsp_stability_single (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp km μ : ℝ)
    (hpar : ParamCond kp km μ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (D0 : Set R2)
    (hD0 : IsOpen D0) (hb : Bornology.IsBounded D0) (hsub : D0 ⊆ Dminus f) :
    ∃ C : ℝ, ∀ (d1 d2 : ℝ → ℂ) (zp zm : R2 → ℂ) (hp hm : ℝ) (Dzp Dzm : R2 → (R2 →L[ℝ] ℂ)),
      fsup f < hp → hm < finf f →
      ContDiffOn ℝ 2 zp (Dplus f) → ContDiffOn ℝ 2 zm (Dminus f) →
      IsBC1On (stripPlus f hp) zp Dzp → IsBC1On (stripMinus f hm) zm Dzm →
      IsHelmholtzOn (Dplus f) kp zp → IsHelmholtzOn (Dminus f) km zm →
      (∀ s, zp (gpt f s) - zm (gpt f s) = d1 s) →
      (∀ s, Dzp (gpt f s) (normal f s) - (μ : ℂ) * Dzm (gpt f s) (normal f s) = d2 s) →
      (∃ β C' : ℝ, (∀ x ∈ Dplus f, 1 ≤ |x 1| → |x 1| ^ β * ‖zp x‖ ≤ C') ∧
        ∀ x ∈ Dminus f, 1 ≤ |x 1| → |x 1| ^ β * ‖zm x‖ ≤ C') →
      IsUPRC (Dplus f) kp zp → IsDPRC (Dminus f) km zm →
      IsBC1AlphaGam f α d1 → IsBC0AlphaGam f α d2 →
      h1Norm D0 zm ≤ ENNReal.ofReal (C * (holderNorm1 f α d1 + holderNorm0 f α d2)) := by sorry

end RoughSurfaceScattering
