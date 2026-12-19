-- Prove2me | Theorems.hex_f5.hex_a5.Thm_ChoresWMMS_multiscale_integral_identities
-- name    : ChoresWMMS.multiscale_integral_identities
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:38:24.420903+00:00
-- url     : https://prove2.me/theorems/f5a5e090-670a-5529-8990-20c74e425585
-- title:
--   Correction-term cancellation identities of Theorem 4.8
-- statement:
--   The three integral identities used to cancel the correction terms in the multiscale fractional bound (Theorem 4.8).
--
--   Let $0<\rho<r$ and let $J$ be integrable on $[\rho,r]$. Put $Q(s)=\int_\rho^s J(q)\,\frac{dq}{q}$. Then
--   $$
--   \int_\rho^r\frac{J(s)-Q(s)}{s^2}\,ds=\frac{Q(r)}{r},
--   $$
--   $$
--   \int_\rho^r\frac{\ln s}{s^2}\,ds+\frac{\ln r}{r}=\frac{1+\ln\rho}{\rho}-\frac1r,
--   \qquad
--   \int_\rho^r\frac{ds}{s}+1=1+\ln\frac r\rho .
--   $$
--
--   In the proof of Theorem 4.8, the all-scale inequality (12) is divided by $s^2$, integrated over $[\rho,r]$, and added to its value at $s=r$ divided by $r$. The first identity shows that the correction integrals collapse to $Q(r)/r$, which then cancels against the endpoint term. The other two produce the coefficients $(1+\ln\rho)/\rho-1/r$ of $P$ and $1+\ln(r/\rho)$ of $W$ in eq. (17), and hence the value $\beta(\rho,r)$ of eq. (16).
--
--   **Formalization Note** Integrals are oriented interval integrals `∫ s in ρ..r`; integrability of $J$ is `IntervalIntegrable J volume ρ r`.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), proof of Theorem 4.8, p. 9: 'The correction integral is ∫_ρ^r (J(s) − Q(s))/s^2 ds = ∫_ρ^r (Q(s)/s)′ ds = Q(r)/r ... Also, ∫_ρ^r ln s/s^2 ds + ln r/r = (1 + ln ρ)/ρ − 1/r, ∫_ρ^r ds/s + 1 = 1 + ln(r/ρ).'

import Mathlib

namespace ChoresWMMS

open MeasureTheory Set intervalIntegral

theorem multiscale_integral_identities (J : ℝ → ℝ) (ρ r : ℝ) (hρ0 : 0 < ρ) (hρr : ρ < r)
    (hJ : IntervalIntegrable J volume ρ r) :
    ∫ s in ρ..r, (J s - ∫ q in ρ..s, J q / q) / s ^ 2 = (∫ q in ρ..r, J q / q) / r ∧
    (∫ s in ρ..r, Real.log s / s ^ 2) + Real.log r / r = (1 + Real.log ρ) / ρ - 1 / r ∧
    (∫ s in ρ..r, 1 / s) + 1 = 1 + Real.log (r / ρ) := by sorry

end ChoresWMMS
