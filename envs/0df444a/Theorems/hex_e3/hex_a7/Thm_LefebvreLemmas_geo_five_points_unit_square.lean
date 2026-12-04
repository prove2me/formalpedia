-- Prove2me | Theorems.hex_e3.hex_a7.Thm_LefebvreLemmas_geo_five_points_unit_square
-- name    : LefebvreLemmas.geo_five_points_unit_square
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:36:08.750683+00:00
-- url     : https://prove2.me/theorems/e3a73b1e-c10e-59ad-8dc5-749f6f6a71ea
-- title:
--   Five points unit square
-- statement:
--   Let $p_1,\dots,p_5\in[0,1]^2$. Then there exist $i\ne j$ with
--   $$\|p_i-p_j\|_2^2\le\tfrac12,\qquad\text{i.e. } \|p_i-p_j\|_2\le\tfrac{\sqrt2}{2}.$$
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original formalization; folklore (classical pigeonhole problem on the four half-size sub-squares).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas

/-- Among any five points of the closed unit square, two (with distinct indices) are at Euclidean distance at most `√2 / 2` (squared distance at most `1/2`). -/
theorem geo_five_points_unit_square (p : Fin 5 → ℝ × ℝ)
    (hp : ∀ i, 0 ≤ (p i).1 ∧ (p i).1 ≤ 1 ∧ 0 ≤ (p i).2 ∧ (p i).2 ≤ 1) :
    ∃ i j, i ≠ j ∧ ((p i).1 - (p j).1) ^ 2 + ((p i).2 - (p j).2) ^ 2 ≤ 1 / 2 := by
  sorry

end LefebvreLemmas
