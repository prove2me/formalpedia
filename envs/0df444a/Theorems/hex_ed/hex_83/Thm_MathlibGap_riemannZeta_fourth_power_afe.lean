-- Prove2me | Theorems.hex_ed.hex_83.Thm_MathlibGap_riemannZeta_fourth_power_afe
-- name    : MathlibGap.riemannZeta_fourth_power_afe
-- status  : Proved
-- author  : @domodus
-- created : 2026-11-27T18:35:51.128985+00:00
-- url     : https://prove2.me/theorems/ed8388fb-e70c-4ded-ba85-70b0d2380dea
-- title:
--   Approximate functional equation for $|\zeta(1/2+it)|^4$ with weight $G(s)=e^{s^2}$
-- statement:
--   Let $d(n)$ be the number of divisors of $n$ and $\Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2)$. For real $t$ and complex $s$ put
--   $$g_t(s)=\left(\frac{\Gamma_{\mathbb R}(\frac12+s+it)\,\Gamma_{\mathbb R}(\frac12+s-it)}{\Gamma_{\mathbb R}(\frac12+it)\,\Gamma_{\mathbb R}(\frac12-it)}\right)^2,$$
--   and for $x>0$ define the weight
--   $$V_t(x)=\frac1{2\pi i}\int_{(1)}e^{s^2}\,g_t(s)\,x^{-s}\,\frac{ds}{s}=\frac1{2\pi}\int_{\mathbb R}e^{(1+iy)^2}\,g_t(1+iy)\,x^{-1-iy}\,\frac{dy}{1+iy}.$$
--   For $a,b\ge1$ let
--   $$A_t(a,b)=\frac{d(a)\,d(b)}{\sqrt{ab}}\Big(\frac ba\Big)^{it}V_t(ab),$$
--   and $A_t(a,b)=0$ if $a=0$ or $b=0$. Then there is a constant $C$ such that for every $t\ge1$ the double series $\sum_{a,b}A_t(a,b)$ converges absolutely and
--   $$\Big|\,|\zeta(\tfrac12+it)|^4-2\sum_{a,b\ge1}A_t(a,b)\Big|\le C\,e^{-t}.$$
--   The proof moves the line of integration of $e^{s^2}\Lambda(\frac12+s+it)^2\Lambda(\frac12+s-it)^2/s$ from $\operatorname{Re}s=1$ to $\operatorname{Re}s=-1$, with $\Lambda$ the completed zeta function. The functional equation $\Lambda(s)=\Lambda(1-s)$ maps the left line onto the right one, the pole at $s=0$ gives $|\zeta(\frac12+it)|^4$, and the poles at $s=\frac12\pm it$ give the $O(e^{-t})$ error.
-- source:
--   H. Iwaniec and E. Kowalski, Analytic Number Theory, AMS Colloquium Publications 53 (2004), Theorem 5.3, applied to zeta(1/2+s+it) zeta(1/2+s-it) squared with G(s)=exp(s^2). Formalized for Prove2Me, Lindelöf hypothesis mission, milestone 17 (fourth moment of zeta).

import Mathlib

open Complex

namespace MathlibGap

theorem riemannZeta_fourth_power_afe :
    let g : ℝ → ℂ → ℂ := fun t s =>
      (Gammaℝ (1 / 2 + s + t * I) * Gammaℝ (1 / 2 + s - t * I) /
        (Gammaℝ (1 / 2 + t * I) * Gammaℝ (1 / 2 - t * I))) ^ 2
    let V : ℝ → ℝ → ℂ := fun t x =>
      (1 / (2 * Real.pi)) * ∫ y : ℝ, cexp ((1 + y * I) ^ 2) * g t (1 + y * I) *
        (x : ℂ) ^ (-(1 + y * I)) / (1 + y * I)
    let a : ℝ → ℕ × ℕ → ℂ := fun t p =>
      if p.1 = 0 ∨ p.2 = 0 then 0 else
        ((ArithmeticFunction.sigma 0 p.1 : ℕ) : ℂ) * ((ArithmeticFunction.sigma 0 p.2 : ℕ) : ℂ) /
          (Real.sqrt ((p.1 : ℝ) * p.2) : ℂ) * ((p.2 : ℂ) / p.1) ^ ((t : ℂ) * I) *
          V t ((p.1 : ℝ) * p.2)
    ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t →
      Summable (a t) ∧
      ‖(((‖riemannZeta (1 / 2 + t * I)‖ ^ 4 : ℝ)) : ℂ) - 2 * ∑' p, a t p‖ ≤ C * Real.exp (-t) := by sorry

end MathlibGap
