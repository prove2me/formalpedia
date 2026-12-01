-- Prove2me | Theorems.hex_dc.hex_da.Thm_LL_CritZeroGrid1201_thirteen_grid_lower
-- name    : LL_CritZeroGrid1201.thirteen_grid_lower
-- status  : Open
-- author  : @sthubbar
-- created : 2026-12-01T05:54:50.220755+00:00
-- url     : https://prove2.me/theorems/dcdafa87-6b2a-50e2-a12d-4b6f18ade464
-- title:
--   Grid lower bound below the low zero, modulus 13
-- statement:
--   For every primitive Dirichlet character $\chi$ modulo $q = 13$ and every natural number $k < 92$, $|L(\tfrac12 + (2k+1)\tfrac{19}{4000} i, \chi)| \ge \tfrac{1}{100}$. Here $q$ is a nonzero natural number; the lab file declares it in a variable block, and the statement includes it explicitly.
-- source:
--   H. A. Helfgott, The ternary Goldbach problem, arXiv:1305.2897v4, Section 4.6, page 56, https://arxiv.org/abs/1305.2897; numerical step after D. J. Platt, Computing degree 1 L-functions rigorously, PhD thesis, University of Bristol, 2011

import Mathlib

open Complex Set

namespace LL_CritZeroGrid1201
variable {q : ℕ} [NeZero q] in
theorem thirteen_grid_lower (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 13)
    (k : ℕ) (hk : k < 92) :
    1 / 100 ≤ ‖DirichletCharacter.LFunction χ ⟨1 / 2, (2 * k + 1) * (19 / 4000)⟩‖ := by sorry
end LL_CritZeroGrid1201
