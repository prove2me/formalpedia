-- Prove2me | Theorems.hex_ee.hex_44.Thm_ChoresWMMS_rational_parameters_value
-- name    : ChoresWMMS.rational_parameters_value
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:25:22.142667+00:00
-- url     : https://prove2.me/theorems/ee44f290-dc50-55b6-b985-0a705c2872a6
-- title:
--   $\alpha(689/625,\,15109/5000)\in(4.1242345292,\,4.1242345294)$
-- statement:
--   The explicit rational parameters are within $3\cdot10^{-9}$ of optimal (equation (20)).
--
--   For the rational parameters $\rho=689/625$ and $r=15109/5000$ of equation (20),
--   $$
--   4.1242345292<\alpha(\rho,r)=\rho+\frac{1+\ln(r/\rho)}{\dfrac{1+\ln\rho}{\rho}-\dfrac1r}<4.1242345294 .
--   $$
--
--   Equation (20) fixes these parameters for the polynomial-time $4.12424$ guarantee, and the source asserts that "exact logarithm enclosures establish $\alpha(\rho,r)<\hat\alpha$". This statement gives the enclosure to ten decimal places. Combined with $4.124234527128<\alpha^\star$ (see [alpha_star_twelve_digits](p2m:theorem/4b35095e-7119-500b-b188-8508cb118bb7)), it shows that these rational parameters lose less than $3\cdot10^{-9}$ against the optimum $\alpha^\star$.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), Section 4.2, eq. (20), p. 10: 'For an explicit guarantee, take ρ = 689/625, r = 15109/5000, β̂ = 604367/200000, δ = 10^−6. (20) Exact logarithm enclosures establish α(ρ, r) < α̂.'; α(ρ, r) defined in eq. (3), p. 4.

import Mathlib

namespace ChoresWMMS

theorem rational_parameters_value :
    (4.1242345292 : ℝ) < 689 / 625 + (1 + Real.log ((15109 / 5000) / (689 / 625))) /
        ((1 + Real.log (689 / 625)) / (689 / 625) - 1 / (15109 / 5000)) ∧
    689 / 625 + (1 + Real.log ((15109 / 5000) / (689 / 625))) /
        ((1 + Real.log (689 / 625)) / (689 / 625) - 1 / (15109 / 5000)) < 4.1242345294 := by sorry

end ChoresWMMS
