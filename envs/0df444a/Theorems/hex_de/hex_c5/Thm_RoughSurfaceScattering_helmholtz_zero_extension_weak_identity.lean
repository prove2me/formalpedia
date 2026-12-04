-- Prove2me | Theorems.hex_de.hex_c5.Thm_RoughSurfaceScattering_helmholtz_zero_extension_weak_identity
-- name    : RoughSurfaceScattering.helmholtz_zero_extension_weak_identity
-- status  : Proved
-- author  : @もち
-- created : 2026-12-04T05:00:29.229521+00:00
-- url     : https://prove2.me/theorems/dec52978-4e1b-5edc-8945-bc5e00954a5a
-- title:
--   Green's identity: the zero extension of a Helmholtz solution with vanishing Cauchy data is a distributional solution
-- statement:
--   Let $c<d$ and $k>0$. Let $v\in C^2$ solve $\Delta v+k^2v=0$ in the slab $S=\{c<x_2<d\}$, and suppose $v\to0$ and $\partial_{x_2}v\to0$ as $x\to(t,c)$ within $S$, for every $t\in\mathbb R$. Let $w=v$ on $\{x_2>c\}$ and $w=0$ otherwise. Then for every smooth, compactly supported $\varphi$ with $\operatorname{supp}\varphi\subseteq\{x_2<d\}$,
--   $$\int_{\mathbb R^2}w\,(\Delta\varphi+k^2\varphi)\,dx=0.$$
--
--   This is the weak half of `helmholtz_zero_extension_weak`; continuity of $w$ is proved separately.
--
--   *Proof sketch.*
--   1. $\operatorname{supp}\varphi$ is compact in $\{x_2<d\}$, so it lies in $[-R,R]\times(-\infty,d-\delta]$.
--   2. The pointwise boundary limits are uniform on $[-R,R]\times(c,c+\eta)$, by compactness of $[-R,R]$ and the nhdsWithin limits.
--   3. Green's second identity on $\{x_2>c+\varepsilon\}$, together with $\Delta v=-k^2v$, gives
--   $$\int_{x_2>c+\varepsilon}v(\Delta\varphi+k^2\varphi)=\int_{x_2=c+\varepsilon}(\varphi\,\partial_2v-v\,\partial_2\varphi)\,dx_1.$$
--   4. Let $\varepsilon\downarrow0$. The boundary term tends to $0$ by step 2, and the left side tends to $\int w(\Delta\varphi+k^2\varphi)$ by dominated convergence, since $v$ is bounded near the bottom of the support.
-- source:
--   C. Wu and J. Yang, Direct and inverse acoustic scattering by global rough surfaces, arXiv:2406.06129v2, proof of Theorem 4.4 (extension by zero across a line with vanishing Cauchy data); D. Colton and R. Kress, Inverse Acoustic and Electromagnetic Scattering Theory, Thm. 2.1 (Green's second identity).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology

namespace RoughSurfaceScattering

theorem helmholtz_zero_extension_weak_identity (k : ℝ) (hk : 0 < k) (c d : ℝ) (hcd : c < d)
    (v : R2 → ℂ)
    (hv : ContDiffOn ℝ 2 v {x | c < x 1 ∧ x 1 < d})
    (hH : IsHelmholtzOn {x | c < x 1 ∧ x 1 < d} k v)
    (h0 : ∀ t : ℝ, Tendsto v (𝓝[{x | c < x 1 ∧ x 1 < d}] (pt t c)) (𝓝 0))
    (h1 : ∀ t : ℝ, Tendsto (fun x => fderiv ℝ v x (pt 0 1))
      (𝓝[{x | c < x 1 ∧ x 1 < d}] (pt t c)) (𝓝 0)) :
    ∀ φ : R2 → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ {x | x 1 < d} →
      ∫ x, (if c < x 1 then v x else 0) * (Laplacian.laplacian φ x + ((k : ℂ) ^ 2) * φ x) = 0 := by
  sorry

end RoughSurfaceScattering
