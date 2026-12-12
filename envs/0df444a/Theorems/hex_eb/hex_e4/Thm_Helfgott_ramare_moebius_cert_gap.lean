-- Prove2me | Theorems.hex_eb.hex_e4.Thm_Helfgott_ramare_moebius_cert_gap
-- name    : Helfgott.ramare_moebius_cert_gap
-- status  : Open
-- author  : @Barry_Wu
-- created : 2026-12-12T06:03:03.056437+00:00
-- url     : https://prove2.me/theorems/ebe46b32-86e9-5961-9081-1a80298bf60e
-- title:
--   Ramare 2013 Cor 1.4 (full predicate): |sum mu(n)/n| <= 0.03/log x for all x >= 11815 (certificate)
-- statement:
--   Ramaré\'s explicit Moebius bound (Cor. 1.4 of *From explicit estimates for primes to explicit estimates for the Moebius function*, Acta Arith. 157 (2013)): for every real `x ≥ 11815`, $\left|\sum_{n\le x}\frac{\mu(n)}{n}\right|\le\frac{0.03}{\log x}$, where $\mu$ is the Moebius function. Helfgott proves this in `mobius003.tex` from PlattGRH via Schoenfeld\'s explicit formula, a kernel-checked certificate for `M(x)` and `∑ μ(n)/n`, and the PsiCert bound on the Chebyshev function.

import Mathlib

open Finset
open scoped ArithmeticFunction.Moebius

namespace Helfgott

theorem ramare_moebius_cert_gap (x : ℝ) (hx : 11815 ≤ x) :
    |∑ n ∈ Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ) / n| ≤ 0.03 / Real.log x := by sorry

end Helfgott
