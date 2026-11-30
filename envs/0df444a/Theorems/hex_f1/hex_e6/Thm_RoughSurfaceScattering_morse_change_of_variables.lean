-- Prove2me | Theorems.hex_f1.hex_e6.Thm_RoughSurfaceScattering_morse_change_of_variables
-- name    : RoughSurfaceScattering.morse_change_of_variables
-- status  : Proved
-- author  : @もち
-- created : 2026-11-27T07:44:14.07074+00:00
-- url     : https://prove2.me/theorems/f1e6f70e-1024-5dcf-ace2-a3da33130e16
-- title:
--   One-dimensional Morse change of variables at a nondegenerate maximum
-- statement:
--   Let $\varphi,g$ be smooth with $\varphi'(c)=0$ and $\varphi''(c)<0$. For small $\delta$ there are $\sigma_1,\sigma_2,\eta>0$ and $G$, smooth on $(-\sigma_1-\eta,\sigma_2+\eta)$ with $G(0)=g(c)$, such that for all $x$
--   $$\int_{c-\delta}^{c+\delta}e^{ix\varphi(t)}g(t)\,dt=e^{ix\varphi(c)}\int_{-\sigma_1}^{\sigma_2}e^{-i\frac{|\varphi''(c)|}{2}xs^2}G(s)\,ds .$$
--   *Proof idea.* Write $\varphi(c+u)-\varphi(c)=-u^2q(u)$ with $q(u)=-\int_0^1(1-r)\varphi''(c+ru)\,dr$ smooth and $q(0)=|\varphi''(c)|/2>0$. Then $s(u)=u\sqrt{q(u)/q(0)}$ is a local diffeomorphism with $s'(0)=1$. Substituting $t=c+u(s)$ gives $G(s)=g(c+u(s))\,u'(s)$, with $u'(0)=1$.
-- source:
--   Method of stationary phase (Stein, Harmonic Analysis, Ch. VIII §1.3; Erdélyi, Asymptotic Expansions, §2.9): Morse lemma in one variable.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory

namespace RoughSurfaceScattering

theorem morse_change_of_variables (φ g : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (c : ℝ) (hc : deriv φ c = 0) (h2 : deriv (deriv φ) c < 0) :
    ∃ δ0 > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ ≤ δ0 →
      ∃ σ1 σ2 η : ℝ, 0 < σ1 ∧ 0 < σ2 ∧ 0 < η ∧ ∃ G : ℝ → ℝ,
        ContDiffOn ℝ (⊤ : ℕ∞) G (Set.Ioo (-σ1 - η) (σ2 + η)) ∧ G 0 = g c ∧
        ∀ x : ℝ, (∫ t in (c - δ)..(c + δ), Complex.exp (Complex.I * (x * φ t)) * (g t : ℂ)) =
          Complex.exp (Complex.I * (x * φ c)) *
            ∫ s in (-σ1)..σ2, Complex.exp (-(Complex.I * ((|deriv (deriv φ) c| / 2 : ℝ) * x)) *
              (s : ℂ) ^ 2) * (G s : ℂ) := by sorry

end RoughSurfaceScattering
