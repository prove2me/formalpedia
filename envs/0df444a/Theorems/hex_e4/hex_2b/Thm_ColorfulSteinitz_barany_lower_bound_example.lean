-- Prove2me | Theorems.hex_e4.hex_2b.Thm_ColorfulSteinitz_barany_lower_bound_example
-- name    : ColorfulSteinitz.barany_lower_bound_example
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:51:01.887819+00:00
-- url     : https://prove2.me/theorems/e42bda56-6109-5eed-b324-5dfa20302080
-- title:
--   Bárány Section 4: an $\ell_1$ example with $U(A)\ge d/2$
-- statement:
--   Let $d\ge1$, let $e_1,\dots,e_d$ be the standard basis of $\mathbb R^d$ and $e=e_1+\dots+e_d$, and equip $\mathbb R^d$ with the $\ell_1$ norm. Let $A$ be the $d\times2d$ matrix all of whose rows equal
--
--   $$\Big(e_1,\ e_2,\ \dots,\ e_d,\ -\tfrac ed,\ \dots,\ -\tfrac ed\Big),$$
--
--   so that $\sigma_{2d}(A)=0$. Then for every row-permuted copy $C$ of $A$ (permutations $\pi_1,\dots,\pi_d$ of the $2d$ positions, $c^j_i=a^j_{\pi_j(i)}$) and every column index $i$,
--
--   $$\Big\|\sum_{j=1}^dc^j_i\Big\|_1\ \ge\ \frac d2 .$$
--
--   In particular $\|\sigma_1(C)\|_1\ge d/2$ for every row-permuted copy, so $U(A)\ge d/2$. This is the example of Section 4 of Bárány's matrix Steinitz paper. It shows that the bound $4d-2$ of Theorem 1.3 (for $k\ge d$) is of the right order of magnitude, since all entries have $\ell_1$ norm at most $1$.
--
--   **Formalization Note** The matrix is written out entrywise. Position $i<d$ of a row holds $e_i$, positions $i\ge d$ hold $-e/d$, and the $\ell_1$ norm of the column sum is written as $\sum_t|\cdot|$ over the $d$ coordinates.
-- source:
--   I. Bárány, A matrix version of the Steinitz lemma, arXiv:2308.10102v2, Section 4 'The example giving a lower bound on U(K)', p. 5: 'We start with a d×2d matrix A ∈ A_{d,d,2d} whose rows are identical and are of the form e_1, ..., e_d, −e/d, ..., −e/d ... The ℓ1 norm of the sum of the entries in this column is at least (d − q)(1 − q/d) + q·q/d = ((d − q)² + q²)/d ≥ d/2 ... Consequently U(A) ≥ d/2.'

import Mathlib

namespace ColorfulSteinitz

theorem barany_lower_bound_example (d : ℕ) (hd : 1 ≤ d)
    (π : Fin d → Equiv.Perm (Fin (2 * d))) (c : Fin (2 * d)) :
    (d : ℝ) / 2 ≤ ∑ t : Fin d, |∑ j : Fin d,
      (if ((π j c : Fin (2 * d)) : ℕ) < d then
        (if ((π j c : Fin (2 * d)) : ℕ) = (t : ℕ) then (1 : ℝ) else 0)
      else -(1 / (d : ℝ)))| := by
  sorry

end ColorfulSteinitz
