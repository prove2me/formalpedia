-- Prove2me | Theorems.hex_ed.hex_b3.Thm_ProperEqExtensive_PPADRed_intpoly_no_small_root
-- name    : ProperEqExtensive.PPADRed.intpoly_no_small_root
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:02:20.319888+00:00
-- url     : https://prove2.me/theorems/edb3ad76-11d9-5416-8781-c502fef1550c
-- title:
--   Integer polynomials have no roots in $(0,1/(H+1))$
-- statement:
--   Let $p \in \mathbb{Z}[X]$ be a nonzero polynomial with integer coefficients, all of absolute value at most $H$. Then $p$ has no root in the open interval $(0, 1/(H+1))$: for every real $t$ with
--
--   $$0 < t \quad\text{and}\quad t\,(H+1) < 1,$$
--
--   we have $p(t) \neq 0$.
--
--   Small positive parameters $\varepsilon$ below this threshold therefore cannot be roots of any determinant or minor with bounded integer coefficients. This is how one shows that an LP basis optimal at a tiny $\varepsilon$ stays feasible on the whole interval $(0, \hat\varepsilon]$.
--
--   **Formalization Note** The polynomial is mapped to $\mathbb{R}[X]$ by the integer cast before evaluation.
-- source:
--   Standard root bound for integer polynomials (cf. Cauchy's bound). Used for arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), proof of Theorem 5.7 PPAD membership via Lemma 5.5 (LCP/LP basis stable for all sufficiently small epsilon).

import Mathlib

namespace ProperEqExtensive.PPADRed

theorem intpoly_no_small_root (p : Polynomial ℤ) (hp : p ≠ 0) (H : ℕ) (hH : ∀ i, |p.coeff i| ≤ H) (t : ℝ) (ht0 : 0 < t) (ht : t * (H + 1) < 1) : (p.map (Int.castRingHom ℝ)).eval t ≠ 0 := by sorry

end ProperEqExtensive.PPADRed
