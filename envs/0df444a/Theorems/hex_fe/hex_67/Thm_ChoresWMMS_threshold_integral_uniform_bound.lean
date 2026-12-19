-- Prove2me | Theorems.hex_fe.hex_67.Thm_ChoresWMMS_threshold_integral_uniform_bound
-- name    : ChoresWMMS.threshold_integral_uniform_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:39:33.981487+00:00
-- url     : https://prove2.me/theorems/fe67f59a-360e-569e-950b-5d1f6624a6d3
-- title:
--   $\sup_{q\in[a,b]}J(q)<\infty$ for $a>0$ (Section 4.1.4)
-- statement:
--   $J$ is uniformly bounded on compact positive scale intervals (Section 4.1.4, after (11)).
--
--   Let $N$ be a finite set of agents with positive weights $w_i$ whose maximum is $w^*$, dual multipliers $\lambda_i\ge0$, and let $M$ be a finite set of chores with prices $p_h\ge0$. With
--   $$
--   \omega(t)=\max\{w_i:\lambda_i\le t\}\quad(\max\emptyset=0),\qquad N_q(t)=q\,t\,\omega(t)\,\big|\{h:p_h>q\,t\,\omega(t)\}\big|,\qquad J(q)=\int_0^\infty N_q(t)\,\frac{dt}{t},
--   $$
--   for all $0<a$ and $b$ there is a constant $C$ such that
--   $$
--   J(q)\le C\qquad\text{for every }q\in[a,b].
--   $$
--
--   The source states that the estimates $N_q(t)\le q\,m\,w^*\,t$ near zero and $N_q(t)=0$ for large $t$ "are uniform on compact positive scale intervals". This is what justifies integrating the all-scale inequality (12) over $q\in[\rho,r]$ and interchanging the scale and threshold integrals in (15) and in the proof of Theorem 4.8.
--
--   **Formalization Note** $J(q)$ is the Lebesgue integral of the nonnegative extended-real function $t\mapsto N_q(t)/t$ over $(0,\infty)$, as in the all-scale inequality.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), Section 4.1.4, p. 8, after Eq. (11): 'In addition, near zero, N_q(t) ≤ q m w* t, and for sufficiently large t, ω(t) = w* and N_q(t) = 0. The estimates are uniform on compact positive scale intervals. ... Thus compact scale integrations below are justified by nonnegativity or absolute integrability.'

import Mathlib

namespace ChoresWMMS

open Finset MeasureTheory Set

theorem threshold_integral_uniform_bound {N M : Type} [Fintype N] [Fintype M] (w lam : N → ℝ) (hw : ∀ i, 0 < w i)
    (hlam : ∀ i, 0 ≤ lam i) (p : M → ℝ) (hp : ∀ h, 0 ≤ p h)
    (wstar : ℝ) (hws : ∀ i, w i ≤ wstar) (hws' : ∃ i, w i = wstar)
    (ω : ℝ → ℝ)
    (hω : ∀ t, ω t = if h : (univ.filter fun i => lam i ≤ t).Nonempty then
      (univ.filter fun i => lam i ≤ t).sup' h w else 0)
    (a b : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, ∀ q ∈ Icc a b, ∫⁻ t in Ioi 0, ENNReal.ofReal
      (q * (t * ω t) * ((univ.filter fun h => q * (t * ω t) < p h).card : ℝ) / t) ≤
        ENNReal.ofReal C := by sorry

end ChoresWMMS
