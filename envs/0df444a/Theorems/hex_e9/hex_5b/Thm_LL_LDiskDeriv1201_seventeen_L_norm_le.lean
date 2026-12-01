-- Prove2me | Theorems.hex_e9.hex_5b.Thm_LL_LDiskDeriv1201_seventeen_L_norm_le
-- name    : LL_LDiskDeriv1201.seventeen_L_norm_le
-- status  : Open
-- author  : @sthubbar
-- created : 2026-12-01T05:54:39.992462+00:00
-- url     : https://prove2.me/theorems/e95b54a2-8882-5d3a-b491-f88cdf63433b
-- title:
--   Size of $L(s,\chi)$ on a disk around a low zero, modulus 17
-- statement:
--   Let $\chi$ be a primitive Dirichlet character modulo $q = 17$ such that $L(\rho_0, \chi) = 0$ for some $\rho_0$ with $|\rho_0 - c| < \tfrac{1}{100}$, where $c = \tfrac12 + 0.39131\, i$. Then $|L(w, \chi)| \le 5$ for every $w$ with $|w - c| \le \tfrac{101}{100}$. Here $q$ is a nonzero natural number; the lab file declares it in a variable block, and the statement includes it explicitly.
-- source:
--   H. A. Helfgott, The ternary Goldbach problem, arXiv:1305.2897v4, Section 4.6, page 56, https://arxiv.org/abs/1305.2897; numerical step after D. J. Platt, Computing degree 1 L-functions rigorously, PhD thesis, University of Bristol, 2011

import Mathlib

open Complex Metric

namespace LL_LDiskDeriv1201
variable {q : ℕ} [NeZero q] in
theorem seventeen_L_norm_le (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (ρ₀ : ℂ) (hL : DirichletCharacter.LFunction χ ρ₀ = 0)
    (hd : ‖ρ₀ - ⟨1 / 2, 39131 / 100000⟩‖ < 1 / 100) (w : ℂ)
    (hw : ‖w - ⟨1 / 2, 39131 / 100000⟩‖ ≤ 101 / 100) :
    ‖DirichletCharacter.LFunction χ w‖ ≤ 5 := by sorry
end LL_LDiskDeriv1201
