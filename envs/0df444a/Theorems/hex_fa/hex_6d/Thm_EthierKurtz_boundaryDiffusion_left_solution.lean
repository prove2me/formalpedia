-- Prove2me | Theorems.hex_fa.hex_6d.Thm_EthierKurtz_boundaryDiffusion_left_solution
-- name    : EthierKurtz.boundaryDiffusion_left_solution
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T14:08:41.287403+00:00
-- url     : https://prove2.me/theorems/fa6dbd3f-05fc-4a24-a775-41dcc7112b75
-- title:
--   Admissible solution of $\psi=G\psi$ at the left endpoint
-- statement:
--   Let $-\infty\le r_0<r_1\le\infty$, let $a,b$ be continuous on $I^\circ=(r_0,r_1)$ with $a>0$ there, and fix $r\in I^\circ$. Let $B(x)=\int_r^x 2b/a$ and let $(u(r_0),v(r_0))$ be the endpoint tests of Ethier–Kurtz (8.1.4)–(8.1.7) at the left endpoint. Let $q_0$ be a parameter with $q_0\in[0,1]$ whenever $r_0$ is regular.
--
--   Then there is a nonzero $C^2$ solution $\psi$ on $I^\circ$ of
--
--   $$
--   \psi=\frac a2\psi''+b\psi'
--   $$
--
--   with a finite limit $\ell=\lim_{x\to r_0}\psi(x)$ that satisfies the Feller boundary condition at $r_0$:
--
--   1. if $r_0$ is an **exit** endpoint ($u<\infty$, $v=\infty$), then $\ell=0$;
--   2. if $r_0$ is **regular** ($u,v<\infty$), then $L=\lim_{x\to r_0}e^{B(x)}\psi'(x)$ exists and $q_0\ell=(1-q_0)L$.
--
--   For entrance and natural endpoints only the existence of the finite limit is asserted. This is Feller's construction of the solution of $\lambda u=Gu$ that is admissible at $r_0$ (with $\lambda=1$), obtained from the right-endpoint case by the reflection $x\mapsto-x$. It supplies one of the two fundamental solutions in the Green's function for the resolvent equation of Ethier–Kurtz, Chapter 8, Theorem 1.1.
--
--   **Formalization Note** Limits are taken along the filter of real points approaching $r_0$ from inside $(r_0,r_1)$, which also covers $r_0=-\infty$.
-- source:
--   Ethier and Kurtz, Markov Processes (Wiley 1986), Chapter 8, Section 1, equations (1.3)-(1.11) and proof of Theorem 1.1, pp. 366-367; Feller, Ann. of Math. 55 (1952), Sections 9-12.

import Definitions.hex_fe.hex_73.Def_EthierKurtz_diffusionBoundaryTests

open Filter MeasureTheory
open scoped Topology ENNReal

namespace EthierKurtz

theorem boundaryDiffusion_left_solution
    (r₀ r₁ : EReal) (hends : r₀ < r₁)
    (a b : ℝ → ℝ) (r : ℝ)
    (hr : r₀ < (r : EReal) ∧ (r : EReal) < r₁)
    (ha : ContinuousOn a {x : ℝ | r₀ < (x : EReal) ∧ (x : EReal) < r₁})
    (hb : ContinuousOn b {x : ℝ | r₀ < (x : EReal) ∧ (x : EReal) < r₁})
    (hpos : ∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ → 0 < a x)
    (q₀ : ℝ)
    (hq₀ : (diffusionBoundaryTests a b r r₀).1 < ∞ → (diffusionBoundaryTests a b r r₀).2 < ∞ →
      q₀ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ ψ : ℝ → ℝ,
      ContDiffOn ℝ 2 ψ {x : ℝ | r₀ < (x : EReal) ∧ (x : EReal) < r₁} ∧
      (∀ x : ℝ, r₀ < (x : EReal) → (x : EReal) < r₁ →
        ψ x = a x / 2 * deriv (deriv ψ) x + b x * deriv ψ x) ∧
      (∃ x : ℝ, r₀ < (x : EReal) ∧ (x : EReal) < r₁ ∧ ψ x ≠ 0) ∧
      ∃ ℓ : ℝ,
        Tendsto ψ (Filter.comap (fun x : ℝ => (x : EReal)) (𝓝[Set.Ioo r₀ r₁] r₀)) (𝓝 ℓ) ∧
        ((diffusionBoundaryTests a b r r₀).1 < ∞ → (diffusionBoundaryTests a b r r₀).2 = ∞ →
          ℓ = 0) ∧
        ((diffusionBoundaryTests a b r r₀).1 < ∞ → (diffusionBoundaryTests a b r r₀).2 < ∞ →
          ∃ L : ℝ, Tendsto (fun x => Real.exp (boundaryDriftPrimitive a b r x) * deriv ψ x)
            (Filter.comap (fun x : ℝ => (x : EReal)) (𝓝[Set.Ioo r₀ r₁] r₀)) (𝓝 L) ∧
            q₀ * ℓ = 1 * (1 - q₀) * L) := by sorry
