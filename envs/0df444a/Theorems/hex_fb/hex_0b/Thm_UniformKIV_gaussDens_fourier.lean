-- Prove2me | Theorems.hex_fb.hex_0b.Thm_UniformKIV_gaussDens_fourier
-- name    : UniformKIV.gaussDens_fourier
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:51:34.279571+00:00
-- url     : https://prove2.me/theorems/fb0beba2-3e9e-5123-ba47-af8cc3943d3d
-- title:
--   Fourier inversion formula for a nondegenerate Gaussian density
-- statement:
--   Let $D$ be a real symmetric positive definite $k\times k$ matrix and let
--
--   $$
--   q_D(x)=\frac{1}{(2\pi)^{k/2}(\det D)^{1/2}}\exp\Big(-\tfrac12\, x^{\top}D^{-1}x\Big),\qquad x\in\mathbb R^k,
--   $$
--
--   be the density of the centred Gaussian law $N(0,D)$. Then for every $x\in\mathbb R^k$
--
--   $$
--   q_D(x)=(2\pi)^{-k}\int_{\mathbb R^k} e^{-i\langle t,x\rangle}\,e^{-t^{\top}Dt/2}\,dt .
--   $$
--
--   In words, $q_D$ is recovered from its characteristic function $t\mapsto e^{-t^{\top}Dt/2}$ by the Fourier inversion formula. In the proof of Zaitsev's uniform local estimate (Lemma 4.1) this identity writes both the smoothed density $p(x)$ (with $D=\beta^2 I$) and the comparison density $q(x)$ as Fourier integrals, so that $|p(x)-q(x)|$ is bounded by an integral of the difference of characteristic functions. At $x=0$ it also gives the Gaussian integral $\int e^{-t^{\top}Dt/2}\,dt=(2\pi)^{k/2}(\det D)^{-1/2}$.
--
--   **Formalization Note** The density $q_D$ is `gaussDens D` from the definition file `UniformKIV_conjugateLaw`, and $t^{\top}Dt$ is `quadForm D t t`. The identity is stated in $\mathbb C$, with the real density cast to a complex number.
-- source:
--   Standard Fourier inversion for the Gaussian law, as used in A. Yu. Zaitsev, Estimates of the Lévy–Prokhorov distance in the multivariate central limit theorem for random variables with finite exponential moments, Theory Probab. Appl. 31 (1986), proof of Lemma 4.1, p. 255, integrals (4.8)-(4.11).

import Mathlib
import Definitions.hex_83.hex_10.Def_UniformKIV_conjugateLaw

open MeasureTheory UniformKIV

theorem UniformKIV.gaussDens_fourier {k : ℕ} {D : Matrix (Fin k) (Fin k) ℝ} (hD : D.PosDef)
    (x : EuclideanSpace ℝ (Fin k)) :
    ((gaussDens D x : ℝ) : ℂ) = (((2 * Real.pi) ^ k : ℝ) : ℂ)⁻¹ *
      ∫ t : EuclideanSpace ℝ (Fin k),
        Complex.exp (-((inner ℝ t x : ℝ) : ℂ) * Complex.I) *
          ((Real.exp (-quadForm D t t / 2) : ℝ) : ℂ) := by sorry
