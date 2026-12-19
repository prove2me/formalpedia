-- Prove2me | Theorems.hex_f7.hex_fd.Thm_ChoresWMMS_alpha_star_unique_minimizer
-- name    : ChoresWMMS.alpha_star_unique_minimizer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:56:04.067574+00:00
-- url     : https://prove2.me/theorems/f7fd3b4d-44b9-567f-9383-85a617f849ef
-- title:
--   $\alpha(\rho,r)$ has a unique minimizer $(\rho^*,r^*)$ on $1<\rho<r$
-- statement:
--   The minimizer of $\alpha(\rho,r)$ is unique.
--
--   For $1<\rho<r$ let
--   $$
--   \alpha(\rho,r)=\rho+\frac{1+\ln(r/\rho)}{\dfrac{1+\ln\rho}{\rho}-\dfrac1r}.
--   $$
--   There is exactly one point $(\rho^*,r^*)$ with $1<\rho^*<r^*$ such that $\alpha(\rho^*,r^*)\le\alpha(\rho,r)$ for all $1<\rho<r$.
--
--   The source's proof of Lemma 4.1 locates the optimum through a unique critical point in $x=r/\rho$ for each fixed $\rho$, followed by a unique interior minimizer of the reduced one-variable function. This statement records the resulting global uniqueness of the optimal parameters $(\rho^*,r^*)\approx(1.10243,\,3.02180)$. Concretely, $\rho^*=\exp\bigl(\frac{2+\ln x^*}{x^*}-1\bigr)$ and $r^*=\rho^*x^*$, where $x^*$ is the root of eq. (32).
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), Appendix 7, Proof of Lemma 4.1, p. 17: 'It vanishes at a unique x > 1 ... Its unique interior minimizer satisfies x² = (1 + x)(1 + ln x). (32) This gives the numerical parameter values ρ∗ ≈ 1.1024340960285306, r∗ ≈ 3.0218004310998404'.

import Mathlib

namespace ChoresWMMS

theorem alpha_star_unique_minimizer :
    ∃! p : ℝ × ℝ, 1 < p.1 ∧ p.1 < p.2 ∧
      ∀ ρ r : ℝ, 1 < ρ → ρ < r →
        p.1 + (1 + Real.log (p.2 / p.1)) / ((1 + Real.log p.1) / p.1 - 1 / p.2) ≤
          ρ + (1 + Real.log (r / ρ)) / ((1 + Real.log ρ) / ρ - 1 / r) := by sorry

end ChoresWMMS
