-- Prove2me | Theorems.hex_ec.hex_7f.Thm_UniformKIV_zaitsev_lemma_3_2
-- name    : UniformKIV.zaitsev_lemma_3_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:07:40.79047+00:00
-- url     : https://prove2.me/theorems/ec7f06e7-3f17-5e45-8e87-01af22ea44c3
-- title:
--   Lemma 3.2 — saddle point of the conjugate smoothed sum
-- statement:
--   Let $\nu$ be a probability law on $\mathbb R^k$ with mean $0$ and $\|y\|\le a$ $\nu$-a.s., where $a>0$. Let $\xi_1,\dots,\xi_n$ be i.i.d. with law $\nu$, put $S_n=n^{-1/2}(\xi_1+\dots+\xi_n)$ and $\tau=a/\sqrt n$, and let $W\sim N(0,I_k)$ be independent of $S_n$. Write $\bar S=S_n+\beta W$; its covariance matrix is $D=\mathrm{cov}(\nu)+\beta^2I_k$. Let $\sigma_0>0$ satisfy $\sigma_0^2\|u\|^2\le u^{\mathsf T}Du$ for all $u$.
--
--   There are absolute constants $c_0,c_1,c_2,c_3>0$ such that the following holds. Write $Q(x)=x^{\mathsf T}D^{-1}x=\|D^{-1/2}x\|^2$. Then for every $x\in\mathbb R^k$ with
--   $$c_0\,\frac{\tau}{\sigma_0}\,Q(x)^{1/2}\le 1$$
--   there is a parameter $\tilde h=\tilde h(x)$ with the following properties.
--
--   1. It solves the saddle-point equation $E\bar S_{\tilde h}=x$, where $\bar S_h$ has the conjugate law of $\bar S$ with parameter $h$. Explicitly,
--   $$\sqrt n\; m\big(\bar\nu(\tilde h/\sqrt n)\big)+\beta^2\tilde h=x .$$
--   2. $\|\tilde h\|\tau\le 1/2$.
--   3. $(\tilde h^{\mathsf T}D\tilde h)^{1/2}\le c_1\,Q(x)^{1/2}$.
--   4. $\|D^{1/2}\tilde h-D^{-1/2}x\|\le c_2\,\tau\sigma_0^{-1}Q(x)$; in squared form,
--   $$\tilde h^{\mathsf T}D\tilde h-2\langle\tilde h,x\rangle+Q(x)\le\big(c_2\,\tau\sigma_0^{-1}Q(x)\big)^2 .$$
--   5. The tilted exponential moment has an explicit quadratic exponent:
--   $$\Big|\ln E\exp\{\langle\bar S,\tilde h\rangle-\langle x,\tilde h\rangle\}+\tfrac12Q(x)\Big|\le c_3\,\tau\sigma_0^{-1}Q(x)^{3/2}.$$
--   Here $\ln E e^{\langle\bar S,h\rangle}=n\ln\int e^{\langle h/\sqrt n,y\rangle}\nu(dy)+\beta^2\|h\|^2/2$.
--
--   This is the choice of the conjugate parameter used in the theory of large deviations. It turns the density of $\bar S$ at a point $x$ into the density of a conjugate law at its own mean (Lemma 5.1).
--
--   **Formalization Note** Vectors live in `EuclideanSpace ℝ (Fin k)`. $\mathrm{cov}$, $D(\nu,\beta)=\mathrm{cov}(\nu)+\beta^2I$, $\bar\nu(v)$, the mean vector and $\varphi_D$ are the platform definitions `covMat`, `smoothCov`, `tilt`, `meanVec`, `gaussDens`; `smoothDensity n ν β` is the density of $S_n+\beta W$. The positive number $\sigma_0$ may be any lower bound for the square root of the smallest eigenvalue of $D$.
-- source:
--   A. Yu. Zaitsev, Estimates of the Lévy–Prokhorov distance in the multivariate central limit theorem for random variables with finite exponential moments, Teor. Veroyatn. Primen. 31(2) (1986) 246–265, §3, Lemma 3.2, pp. 253–254, eqs. (3.7)–(3.11), specialised to summands bounded by a (mean-zero laws on the ball of radius a lie in B_k(a) ⊆ A_k(c a), p. 248), with absolute constants.

import Mathlib
import Definitions.hex_83.hex_10.Def_UniformKIV_conjugateLaw

open MeasureTheory UniformKIV

theorem UniformKIV.zaitsev_lemma_3_2 :
    ∃ c0 c1 c2 c3 : ℝ, 0 < c0 ∧ 0 < c1 ∧ 0 < c2 ∧ 0 < c3 ∧
      ∀ (k : ℕ) (ν : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ν] (a : ℝ),
      0 < a → (∀ᵐ y ∂ν, ‖y‖ ≤ a) → ∫ y, y ∂ν = 0 →
      ∀ n : ℕ, 1 ≤ n → ∀ β σ0 : ℝ, 0 < σ0 →
      (∀ u : EuclideanSpace ℝ (Fin k), σ0 ^ 2 * ‖u‖ ^ 2 ≤ quadForm (smoothCov ν β) u u) →
      ∀ x : EuclideanSpace ℝ (Fin k),
        c0 * (a / Real.sqrt n) / σ0 * Real.sqrt (quadForm (smoothCov ν β)⁻¹ x x) ≤ 1 →
        ∃ h : EuclideanSpace ℝ (Fin k),
          Real.sqrt n • meanVec (tilt ν ((Real.sqrt n)⁻¹ • h)) + β ^ 2 • h = x ∧
          ‖h‖ * (a / Real.sqrt n) ≤ 1 / 2 ∧
          Real.sqrt (quadForm (smoothCov ν β) h h) ≤
            c1 * Real.sqrt (quadForm (smoothCov ν β)⁻¹ x x) ∧
          quadForm (smoothCov ν β) h h - 2 * inner ℝ h x + quadForm (smoothCov ν β)⁻¹ x x ≤
            (c2 * (a / Real.sqrt n) / σ0 * quadForm (smoothCov ν β)⁻¹ x x) ^ 2 ∧
          |(n : ℝ) * Real.log (∫ y, Real.exp (inner ℝ ((Real.sqrt n)⁻¹ • h) y) ∂ν) +
              β ^ 2 * ‖h‖ ^ 2 / 2 - inner ℝ h x + quadForm (smoothCov ν β)⁻¹ x x / 2| ≤
            c3 * (a / Real.sqrt n) / σ0 * (quadForm (smoothCov ν β)⁻¹ x x *
              Real.sqrt (quadForm (smoothCov ν β)⁻¹ x x)) := by sorry
