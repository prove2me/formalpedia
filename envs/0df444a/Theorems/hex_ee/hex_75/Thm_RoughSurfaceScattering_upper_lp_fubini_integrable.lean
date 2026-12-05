-- Prove2me | Theorems.hex_ee.hex_75.Thm_RoughSurfaceScattering_upper_lp_fubini_integrable
-- name    : RoughSurfaceScattering.upper_lp_fubini_integrable
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T04:29:40.718095+00:00
-- url     : https://prove2.me/theorems/ee750acb-24f9-596d-accd-c92be59b3437
-- title:
--   Integrability on R^2 of the iterated kernels in the trace representation of upper layer potentials
-- statement:
--   Let $f\in BC^{1,1}$, $k_+>0$, $h_-<\inf f$ and $h>\sup f$. Let $\varphi\in BC^{1,\alpha}(\Gamma)$ and $\psi\in BC^{0,\alpha}(\Gamma)$, and fix $x$ with $x_2>h$. Then both functions
--   $$(s,t)\mapsto\partial_{y_2}\Phi_{k_+}\big(x,(t,h)\big)\,G\big((t,h),\gamma(s)\big)\,\psi(s)\,|\gamma'(s)|,$$
--   $$(s,t)\mapsto\partial_{y_2}\Phi_{k_+}\big(x,(t,h)\big)\,\partial_{n'(\gamma(s))}G\big((t,h),\gamma(s)\big)\,\varphi(s)\,|\gamma'(s)|$$
--   are Lebesgue integrable on $\mathbb R^2$. Here $G=G^{+(I)}_{k_+}(\cdot,\cdot;h_-)$ and $\gamma(s)=(s,f(s))$.
--
--   This lets Fubini's theorem interchange the boundary integral of a layer potential with the half-plane representation integral.
--
--   *Proof sketch.*
--   1. The factor $\partial_{y_2}\Phi(x,(t,h))$ is bounded by $C_x(1+|t|)^{-3/2}$, since $x_2>h$.
--   2. Because $\gamma(s)_2\le\sup f<h$, the points $(t,h)$ and $\gamma(s)$ are separated by at least $h-\sup f>0$. Hence $|G|$ and $|\partial_{n'}G|$ are bounded by $C(1+|t-s|)^{-3/2}$ (kernel decay).
--   3. The densities and $|\gamma'|$ are bounded.
--   4. Therefore the modulus is at most $C(1+|t|)^{-3/2}(1+|t-s|)^{-3/2}$, which is integrable on $\mathbb R^2$. The functions are continuous, hence measurable.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, Lemma 2.1 (kernel decay) and Sect. 4; S. N. Chandler-Wilde, Math. Methods Appl. Sci. 20 (1997), Lemma 2.2 (decay of G and its derivatives).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem upper_lp_fubini_integrable (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp : ℝ) (hkp : 0 < kp)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm : ℝ) (hhm : hm < finf f) (φ ψ : ℝ → ℂ)
    (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) (h : ℝ) (hh : fsup f < h)
    (x : R2) (hx : h < x 1) :
    Integrable (fun p : ℝ × ℝ => dPhi_dy2 kp x (pt p.2 h) *
      (Gimp kp hm 1 (pt p.2 h) (gpt f p.1) * ψ p.1 * (arcDen f p.1 : ℂ)))
      (volume.prod volume) ∧
    Integrable (fun p : ℝ × ℝ => dPhi_dy2 kp x (pt p.2 h) *
      (fderiv ℝ (fun y => Gimp kp hm 1 (pt p.2 h) y) (gpt f p.1) (normalUp f p.1) * φ p.1 *
        (arcDen f p.1 : ℂ)))
      (volume.prod volume) := by
  sorry

end RoughSurfaceScattering
