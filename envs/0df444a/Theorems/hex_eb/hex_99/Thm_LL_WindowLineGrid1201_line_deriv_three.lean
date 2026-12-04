-- Prove2me | Theorems.hex_eb.hex_99.Thm_LL_WindowLineGrid1201_line_deriv_three
-- name    : LL_WindowLineGrid1201.line_deriv_three
-- status  : Proved
-- author  : @sthubbar
-- created : 2026-12-01T05:55:00.848398+00:00
-- url     : https://prove2.me/theorems/eb996e05-7b47-56d6-8a0f-4372210b4cc1
-- title:
--   Derivative of $L(1/2+it,\chi)$ on $1 \le t \le 2\pi e/3$, modulus 3
-- statement:
--   For every primitive Dirichlet character $\chi$ modulo $q = 3$ and every real $t$ with $1 \le t \le 2\pi e/q$, $|L'(\tfrac12 + ti, \chi)| \le 2$. Here $q$ is a nonzero natural number; the lab file declares it in a variable block, and the statement includes it explicitly.
-- source:
--   H. A. Helfgott, The ternary Goldbach problem, arXiv:1305.2897v4, Section 4.6, page 56, https://arxiv.org/abs/1305.2897; numerical step after D. J. Platt, Computing degree 1 L-functions rigorously, PhD thesis, University of Bristol, 2011

import Mathlib

open Complex Set

namespace LL_WindowLineGrid1201
variable {q : ℕ} [NeZero q] in
theorem line_deriv_three (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 3)
    {t : ℝ} (ht1 : 1 ≤ t) (ht : t ≤ 2 * Real.pi * Real.exp 1 / (q : ℝ)) :
    ‖deriv (DirichletCharacter.LFunction χ) (1 / 2 + t * I)‖ ≤ 2 := by sorry
end LL_WindowLineGrid1201
