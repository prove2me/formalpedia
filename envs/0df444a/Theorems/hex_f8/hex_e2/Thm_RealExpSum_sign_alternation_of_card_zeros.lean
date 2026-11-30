-- Prove2me | Theorems.hex_f8.hex_e2.Thm_RealExpSum_sign_alternation_of_card_zeros
-- name    : RealExpSum.sign_alternation_of_card_zeros
-- status  : Proved
-- author  : @shosonoda
-- created : 2026-11-29T00:42:31.786126+00:00
-- url     : https://prove2.me/theorems/f8e24735-5843-549d-b19c-e375c98a1767
-- title:
--   Real exponential sums with $n$ terms and $n-1$ zeros: the coefficients alternate in sign
-- statement:
--   This is the extremal case of Descartes' rule of signs for real exponential sums (Dirichlet polynomials).
--
--   Let $n\ge1$, let $\lambda_0<\lambda_1<\dots<\lambda_{n-1}$ be real numbers, and let $c_0,\dots,c_{n-1}$ be real numbers that are not all zero. Consider the exponential sum
--
--   $$
--   f(t)=\sum_{j=0}^{n-1}c_j\,e^{\lambda_jt},\qquad t\in\mathbb R .
--   $$
--
--   Suppose that $f$ vanishes at $n-1$ distinct real points $z_1,\dots,z_{n-1}$. Then there is a sign $\varepsilon\in\{1,-1\}$ such that
--
--   $$
--   \varepsilon\,(-1)^j\,c_j>0\quad\text{for all }0\le j\le n-1,
--   \qquad\text{and}\qquad
--   \varepsilon\,f(t)>0\quad\text{for all }t<\min_i z_i .
--   $$
--
--   In particular no coefficient vanishes, consecutive coefficients have opposite signs, and to the left of its zeros $f$ has the sign of $c_0$, the coefficient of the smallest exponent.
--
--   A nonzero exponential sum with $n$ terms has at most $n-1$ real zeros, and the statement describes the sums that attain this bound. It determines the sign of such a sum on every interval between consecutive zeros, which is the input of comparison arguments for interpolating exponential sums, Müntz polynomials and other Chebyshev systems.
--
--   **Formalization Note** The zeros are given as a finite set $Z$ of real numbers with $|Z|+1=n$ on which $f$ vanishes; multiplicities are not used. The exponents are a strictly increasing family indexed by $\{0,\dots,n-1\}$. For $n=1$ the set $Z$ is empty and the statement says that $f$ has the sign of $c_0$ everywhere.
-- source:
--   G. J. O. Jameson, Counting zeros of generalized polynomials: Descartes' rule of signs and Laguerre's extensions, Math. Gazette 90, no. 518 (2006), 223-234, https://www.maths.lancs.ac.uk/~jameson/zeros.pdf, Section 3. The first conclusion follows from Theorem 3.1 there (Descartes' rule of signs for Dirichlet polynomials, due to Laguerre: the number of zeros of $\sum_j a_je^{p_jx}$ with $p_1>\dots>p_n$ is at most the number of sign changes of $(a_j)$) and from remark (i) preceding it (a sequence of $n$ terms has at most $n-1$ sign changes). The second conclusion is the behaviour of the sum as $x\to-\infty$ used in the proof of Proposition 3.6 there. The statement is step 2 of the accepted proof of `SampQueryLB.WarmSLC.borwein_erdelyi_endpoint`.

import Mathlib

namespace RealExpSum

/-- **Exponential sums with the largest number of zeros: the coefficients alternate in sign.**
Let `lam 0 < lam 1 < ... < lam (n - 1)` be real exponents and `f(t) = Σ_j c_j e^{lam_j t}` a real
exponential sum whose coefficients are not all zero. If `f` vanishes at `n - 1` distinct real
points (the finite set `Z`), then there is a sign `ε = 1` or `ε = -1` such that
`ε (-1)^j c_j > 0` for every `j`, and `ε f(t) > 0` for every `t` to the left of all the zeros.

This is the extremal case of Descartes' rule of signs for Dirichlet polynomials (Laguerre):
G. J. O. Jameson, *Counting zeros of generalized polynomials: Descartes' rule of signs and
Laguerre's extensions*, Math. Gazette 90, no. 518 (2006), 223-234, Theorem 3.1.

**Formalization Note.** The zeros are a finite set `Z` of real numbers with `Z.card + 1 = n`;
multiplicities are not used. For `n = 1` the set `Z` is empty and `f` has the sign of `c 0`
everywhere. -/
theorem sign_alternation_of_card_zeros {n : ℕ} (lam c : Fin n → ℝ) (hlam : StrictMono lam)
    (hc : ∃ j, c j ≠ 0) (Z : Finset ℝ)
    (hZ : ∀ z ∈ Z, ∑ j, c j * Real.exp (lam j * z) = 0) (hcard : Z.card + 1 = n) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ (∀ j : Fin n, 0 < ε * (-1) ^ (j : ℕ) * c j) ∧
      ∀ t : ℝ, (∀ z ∈ Z, t < z) → 0 < ε * ∑ j, c j * Real.exp (lam j * t) := by sorry

end RealExpSum
