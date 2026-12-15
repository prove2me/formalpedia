-- Prove2me | Theorems.hex_fd.hex_05.Thm_ChalmersZiegler2026_torus_unbounded_of_main
-- name    : ChalmersZiegler2026.torus_unbounded_of_main
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T20:31:05.900205+00:00
-- url     : https://prove2.me/theorems/fd055bd7-a9a7-5d1a-b341-b22601532be5
-- title:
--   Corollary 1.2 from Theorem 1.1
-- statement:
--   If Theorem 1.1 holds then for every real M there is a torus equilateral set in some (R/Z)^d, d > 0, with more than M d points.
-- source:
--   L. R. Chalmers and A. S. Ziegler, Kusner's conjecture is false for p = 1: Equilateral sets beyond every linear bound, arXiv:2612.20038 (2026), Corollary 1.2 (cor:torus)

import Definitions.hex_9e.hex_db.Def_ChalmersZiegler2026_Defs
import Mathlib

namespace ChalmersZiegler2026


theorem torus_unbounded_of_main
    (h : ∀ r : ℕ, ∃ d : ℕ, 0 < d ∧ ∃ A : Finset (Fin d → ℝ),
      A.card = r * d + 1 ∧ IsL1Equilateral A) :
    ∀ M : ℝ, ∃ d : ℕ, 0 < d ∧ ∃ B : Finset (Fin d → UnitAddCircle),
      IsTorusEquilateral B ∧ M * d < B.card := by
  sorry

end ChalmersZiegler2026
