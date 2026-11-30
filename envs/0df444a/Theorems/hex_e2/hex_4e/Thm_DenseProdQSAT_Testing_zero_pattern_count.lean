-- Prove2me | Theorems.hex_e2.hex_4e.Thm_DenseProdQSAT_Testing_zero_pattern_count
-- name    : DenseProdQSAT.Testing.zero_pattern_count
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:43:48.393876+00:00
-- url     : https://prove2.me/theorems/e24e15b1-2e5f-4d53-a746-e8ee5523560f
-- title:
--   Rónyai–Babai–Ganapathy zero-pattern bound $\binom{sD+r}{r}$
-- statement:
--   Let $K$ be a field and let $p_1,\dots,p_s\in K[x_1,\dots,x_r]$ be polynomials of total degree at most $D$. The **zero pattern** of the sequence at a point $u\in K^r$ is the set of indices $j$ with $p_j(u)=0$. Then the number of distinct zero patterns realized as $u$ ranges over $K^r$ satisfies
--
--   $$\#\{\,\{j : p_j(u)=0\}\ :\ u\in K^r\,\}\ \le\ \binom{sD+r}{r}.$$
--
--   This is the Rónyai–Babai–Ganapathy bound. In the testing argument it replaces sign-pattern counting (Goldberg–Jerrum, Theorem 4.5 of the source) wherever only vanishing or non-vanishing of polynomials matters: the principal Gram-minor sums $E_r(M)$ of Fact 4.8 are nonnegative, so $E_r(M)>0$ is the same as $E_r(M)\neq0$, and the common-root criterion of Lemma 4.9 is a vanishing condition of a nonnegative polynomial. It therefore bounds pseudo-dimensions and growth functions of rank-defined families by polynomials in the number of points.
--
--   **Formalization Note.** A zero pattern is encoded as the predicate $j\mapsto (p_j(u)=0)$ on $\mathrm{Fin}\,s$; the set of realized patterns is finite and its cardinality is `Set.ncard`. The source states the result for $s\ge r$; the linear-algebra proof gives the same bound without that restriction, which is how it is stated here.
-- source:
--   L. Rónyai, L. Babai, M. K. Ganapathy, On the number of zero-patterns of a sequence of polynomials, J. Amer. Math. Soc. 14 (2001), 717–735, https://www.ams.org/jams/2001-14-03/S0894-0347-01-00367-8/ , Theorem 1.1 (bound C(md+n,n) for m polynomials of degree ≤ d in n variables); used in place of Theorem 4.5 of Liu–Shao–Han–Zhang, STOC 2027 submission #35, pp. 13, 15–18

import Mathlib
set_option autoImplicit false

namespace DenseProdQSAT.Testing

theorem zero_pattern_count {K : Type} [Field K] (r s D : ℕ)
    (p : Fin s → MvPolynomial (Fin r) K) (hp : ∀ j, (p j).totalDegree ≤ D) :
    (Set.range (fun x : Fin r → K => fun j : Fin s => MvPolynomial.eval x (p j) = 0)).ncard ≤
      (s * D + r).choose r := by sorry

end DenseProdQSAT.Testing
