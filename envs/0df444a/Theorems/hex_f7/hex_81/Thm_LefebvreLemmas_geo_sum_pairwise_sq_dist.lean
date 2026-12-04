-- Prove2me | Theorems.hex_f7.hex_81.Thm_LefebvreLemmas_geo_sum_pairwise_sq_dist
-- name    : LefebvreLemmas.geo_sum_pairwise_sq_dist
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:36:12.363811+00:00
-- url     : https://prove2.me/theorems/f781669b-b7ba-5e54-a7b6-2851b6d78009
-- title:
--   Pairwise sq dist sum
-- statement:
--   Let $E$ be a real inner product space, $p_1,\dots,p_n\in E$ with $n\ge1$, and $g=\frac1n\sum_j p_j$. Then
--   $$\sum_{i=1}^n\sum_{j=1}^n \|p_i-p_j\|^2 = 2n\sum_{i=1}^n \|p_i-g\|^2 .$$
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original formalization; folklore (consequence of Leibniz's centroid identity).

import Mathlib

set_option autoImplicit false

open scoped RealInnerProductSpace

universe u v

namespace LefebvreLemmas

/-- The sum of all squared pairwise distances of `n` points equals `2n` times the sum of their squared distances to the centroid. -/
theorem geo_sum_pairwise_sq_dist {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type v} [Fintype ι] [Nonempty ι] (p : ι → E) :
    ∑ i, ∑ j, ‖p i - p j‖ ^ 2 =
      2 * (Fintype.card ι : ℝ) * ∑ i, ‖p i - (Fintype.card ι : ℝ)⁻¹ • ∑ j, p j‖ ^ 2 := by
  sorry

end LefebvreLemmas
