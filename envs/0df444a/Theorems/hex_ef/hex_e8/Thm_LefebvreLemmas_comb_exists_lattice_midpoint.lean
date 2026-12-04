-- Prove2me | Theorems.hex_ef.hex_e8.Thm_LefebvreLemmas_comb_exists_lattice_midpoint
-- name    : LefebvreLemmas.comb_exists_lattice_midpoint
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:32:03.397708+00:00
-- url     : https://prove2.me/theorems/efe85f99-600b-5e1b-a28d-82ef0f546b7a
-- title:
--   Lattice midpoint pigeonhole
-- statement:
--   Among any $2^d+1$ points $p_0,\dots,p_{2^d}$ of $\mathbb{Z}^d$ (repetitions allowed) there are indices $i\neq j$ with $p_i+p_j \in 2\mathbb{Z}^d$, i.e. the midpoint of $p_i$ and $p_j$ is a lattice point.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem comb_exists_lattice_midpoint (d : ℕ) (p : Fin (2 ^ d + 1) → (Fin d → ℤ)) :
    ∃ i j, i ≠ j ∧ ∀ k, 2 ∣ p i k + p j k := by sorry
end LefebvreLemmas
