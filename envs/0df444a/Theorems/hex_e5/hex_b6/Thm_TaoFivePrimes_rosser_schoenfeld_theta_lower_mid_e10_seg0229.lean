-- Prove2me | Theorems.hex_e5.hex_b6.Thm_TaoFivePrimes_rosser_schoenfeld_theta_lower_mid_e10_seg0229
-- name    : TaoFivePrimes.rosser_schoenfeld_theta_lower_mid_e10_seg0229
-- status  : Proved
-- author  : @Nickrobbins95
-- created : 2026-10-09T04:10:08.142898+00:00
-- url     : https://prove2.me/theorems/e5b625fe-d82c-4bbe-868d-af5d710a062a
-- title:
--   Rosser--Schoenfeld (3.14) finite range $10^9< t\le 10^{10}$: certificate segment 229 of 1348
-- statement:
--   Let $\theta(x)=\sum_{p\le x}\log p$ be the Chebyshev theta function ($p$ prime, $\log$ natural), and suppose the integer $B=2695697300996013306564$ satisfies $B/2^{40}\le\theta(2451791540)$.
--
--   Then for every integer $n$ with $2451791540\le n\le 2458270043$,
--
--   $$
--   (n+1)-10\sqrt{n+1}\le\theta(n),
--   $$
--
--   and moreover the integer $A=2702825773417049530966$ satisfies $A/2^{40}\le\theta(2458270044)$.
--
--   Role: this is segment $229$ of $1348$ consecutive segments covering $10^9<n\le 10^{10}$, the finite verification behind the range $10^9<t\le10^{10}$ of Rosser and Schoenfeld's inequality (3.14), $t\,(1-1/(2\log t))<\theta(t)$ (Theorem 4), which is the parent node `TaoFivePrimes.rosser_schoenfeld_theta_lower_analytic_mid`. Since $\theta$ is constant between consecutive integers, the bound at the integers $n$ with $n\le t<n+1$ gives the bound for real $t$, and $20\sqrt t<t/(2\log t)$ holds for $t\ge10^8$. The hypothesis is the lower bound for $\theta$ handed on by the previous segment (for the first segment it is the second conjunct of `TaoFivePrimes.rosser_schoenfeld_theta_lower_mid_lower_cert151`, the last segment of the range $10^8\le n\le10^9$); the second conjunct is the lower bound this segment hands to the next one. Both conjuncts are unconditional finite statements about the primes up to $2458270044$.
--
--   **Formalization Note** The constant $10$ in front of $\sqrt{n+1}$ is a formalization choice: it is weaker than the $2\sqrt{t}$ of Rosser--Schoenfeld's Theorem 19 (which is stated only up to $10^8$) and is all that (3.14) needs on this range. The segment endpoints and the integers $A$, $B$ are the exact values produced by the certificate chain; segment $k$'s $A$ is segment $k+1$'s $B$.
-- source:
--   J. B. Rosser and L. Schoenfeld, Approximate formulas for some functions of prime numbers, Illinois Journal of Mathematics 6 (1962), 64--94, Theorem 4, p. 70, eq. (3.14), https://doi.org/10.1215/ijm/1255631807 (finite verification of the range 10^9 < t <= 10^10, integer certificate segment 229 of 1348; the finite part of the Five Primes node TaoFivePrimes.rosser_schoenfeld_theta_lower_analytic_mid, used in T. Tao, arXiv:1201.6656, Section 9)

import Mathlib.NumberTheory.Chebyshev

namespace TaoFivePrimes

theorem rosser_schoenfeld_theta_lower_mid_e10_seg0229
    (hbase : (2695697300996013306564 : Real) / 2 ^ 40 <= Chebyshev.theta (2451791540 : Real))
    (n : Nat) (h1 : 2451791540 <= n) (h2 : n <= 2458270043) :
    (((n : Real) + 1) - 10 * Real.sqrt ((n : Real) + 1) <= Chebyshev.theta (n : Real)) /\
      ((2702825773417049530966 : Real) / 2 ^ 40 <= Chebyshev.theta (2458270044 : Real)) := by sorry

end TaoFivePrimes
