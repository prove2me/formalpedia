-- Prove2me | Theorems.hex_ed.hex_e5.Thm_LefebvreLemmas_alg_periodic_poly_const
-- name    : LefebvreLemmas.alg_periodic_poly_const
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:28.466485+00:00
-- url     : https://prove2.me/theorems/ede55ccc-1c6d-5c70-a219-7c6fd7d6153d
-- title:
--   Periodic poly const
-- statement:
--   Let $p \in \mathbb{R}[x]$ satisfy $p(x + 1) = p(x)$ for all real $x$. Then $p$ is constant, $p = p(0)$.
--   (The polynomial $p - p(0)$ vanishes at every natural number, hence has infinitely many roots.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Folklore (classical exercise on polynomials).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_periodic_poly_const (p : Polynomial ℝ) (h : ∀ x : ℝ, p.eval (x + 1) = p.eval x) :
    p = Polynomial.C (p.eval 0) := by sorry
end LefebvreLemmas
