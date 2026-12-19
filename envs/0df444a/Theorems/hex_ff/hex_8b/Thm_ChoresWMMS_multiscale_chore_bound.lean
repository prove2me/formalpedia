-- Prove2me | Theorems.hex_ff.hex_8b.Thm_ChoresWMMS_multiscale_chore_bound
-- name    : ChoresWMMS.multiscale_chore_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:38:50.404235+00:00
-- url     : https://prove2.me/theorems/ff8ba883-b5f3-5a9a-a232-2c26b20b00e4
-- title:
--   Per-chore multiscale bound: the correction terms cancel (Lemma 4.7 / Theorem 4.8)
-- statement:
--   This is the per-chore form of the multiscale integration behind Lemma 4.7 and Theorem 4.8 of Nguyen, Elbassioni and Rothe. It is the step in which the scale-dependent correction terms cancel.
--
--   **Setting.** Work in logarithmic scale $x=\ln t$, so that $dt/t$ becomes $dx$ and the rescaling $t\mapsto st$ becomes the translation $x\mapsto x+\sigma$, $\sigma=\ln s$. Let $\Phi:\mathbb R\to[0,\infty)$ be non-decreasing with the exponential growth property
--   $$
--   e^{d}\,\Phi(x)\le\Phi(x+d)\qquad(d\ge0).
--   $$
--   In the paper, $\Phi(x)=e^x\omega(e^x)$, where $\omega(t)=\max\{w_i:\lambda_i\le t\}$ is non-decreasing. Let $p>0$ be the price of one chore, let $1<\rho<r$, and assume $p\le\rho\,\Phi(x_0)$ for some $x_0$. For a scale $\sigma$ put
--   $$
--   g(\sigma,x)=p\,\mathbf 1\{e^{\sigma}\Phi(x)<p\}-\bigl(p-\rho\,\Phi(x+\sigma)\bigr)^+ .
--   $$
--   Summed over chores, $g$ is the left side $F_s(t)+N_s(t)-F_\rho(st)$ of the pointwise inequality (13), since $(p-z)^++z\mathbf 1\{p>z\}=p\mathbf 1\{p>z\}$.
--
--   **Statement.** Integrate first over $x$, then over the scales $s=e^\sigma\in[\rho,r]$ with weight $ds/s^2=e^{-\sigma}d\sigma$, and add the endpoint $s=r$ with weight $1/r$; these are the weights of the proof of Theorem 4.8. Then
--   $$
--   p\Bigl(\frac{1+\ln\rho}{\rho}-\frac1r\Bigr)\ \le\ \int_{\ln\rho}^{\ln r}e^{-\sigma}\!\int_{\mathbb R}g(\sigma,x)\,dx\,d\sigma+\frac1r\int_{\mathbb R}g(\ln r,x)\,dx .
--   $$
--
--   Summing over chores and combining with (13) integrated in $x$ gives the paper's eq. (17), $P\bigl(\frac{1+\ln\rho}{\rho}-\frac1r\bigr)\le W\bigl(1+\ln\frac r\rho\bigr)$, and hence the multiscale fractional bound $\beta(\rho,r)$.
--
--   **Formalization Note** The integrals are Lebesgue integrals of the nonnegative function $g$ (`lintegral` of `ENNReal.ofReal`), so no integrability side conditions are needed. The lemma holds for every such $\Phi$; finiteness of the price data is not used.
-- source:
--   Nguyen, Elbassioni, Rothe, 'Improving the Bounds on Approximating Weighted Maximin Share for Chores', Section 4.1.4-4.1.5, Lemma 4.7 (eqs. (12)-(15)) and proof of Theorem 4.8 (eqs. (16)-(17)), pp. 8-9.

import Mathlib

open MeasureTheory Set

namespace ChoresWMMS

theorem multiscale_chore_bound (Φ : ℝ → ℝ) (hmono : Monotone Φ) (hnn : ∀ x, 0 ≤ Φ x)
    (hgrow : ∀ x d, 0 ≤ d → Real.exp d * Φ x ≤ Φ (x + d))
    (p ρ r : ℝ) (hp : 0 < p) (hρ : 1 < ρ) (hρr : ρ < r) (hhigh : ∃ x, p ≤ ρ * Φ x) :
    ENNReal.ofReal (p * ((1 + Real.log ρ) / ρ - 1 / r)) ≤
      (∫⁻ σ in Icc (Real.log ρ) (Real.log r), ENNReal.ofReal (Real.exp (-σ)) *
          ∫⁻ x, ENNReal.ofReal (p * (if Real.exp σ * Φ x < p then 1 else 0)
            - max (p - ρ * Φ (x + σ)) 0))
        + ENNReal.ofReal (1 / r) *
          ∫⁻ x, ENNReal.ofReal (p * (if Real.exp (Real.log r) * Φ x < p then 1 else 0)
            - max (p - ρ * Φ (x + Real.log r)) 0) := by sorry

end ChoresWMMS
