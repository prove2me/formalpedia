-- Prove2me | Theorems.hex_f1.hex_91.Thm_LL_LCircleGrid1201_thirteen_L_deriv_circle_le
-- name    : LL_LCircleGrid1201.thirteen_L_deriv_circle_le
-- status  : Open
-- author  : @sthubbar
-- created : 2026-12-01T05:54:55.053161+00:00
-- url     : https://prove2.me/theorems/f191bbdf-c8f9-578f-a910-07031472d341
-- title:
--   Derivative of $L(s,\chi)$ on a circle around a low zero, modulus 13
-- statement:
--   Let $\chi$ be a primitive Dirichlet character modulo $q = 13$ such that $L(\rho_0, \chi) = 0$ for some $\rho_0$ with $|\rho_0 - c| < \tfrac{1}{100}$, where $c = \tfrac12 + 0.88396\, i$. Then $|L'(z, \chi)| \le 10$ for every $z$ with $|z - c| = \tfrac{101}{100}$. Here $q$ is a nonzero natural number; the lab file declares it in a variable block, and the statement includes it explicitly.
-- source:
--   H. A. Helfgott, The ternary Goldbach problem, arXiv:1305.2897v4, Section 4.6, page 56, https://arxiv.org/abs/1305.2897; numerical step after D. J. Platt, Computing degree 1 L-functions rigorously, PhD thesis, University of Bristol, 2011

import Mathlib

open Complex Metric Real

namespace LL_LCircleGrid1201
variable {q : ℕ} [NeZero q] in
theorem thirteen_L_deriv_circle_le (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 13) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100) (z : ℂ)
    (hz : ‖z - ⟨1 / 2, 88396 / 100000⟩‖ = 101 / 100) :
    ‖deriv (DirichletCharacter.LFunction χ) z‖ ≤ 10 := by sorry
end LL_LCircleGrid1201
