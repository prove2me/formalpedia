-- Prove2me | Theorems.hex_fb.hex_60.Thm_PvsNP_aligned_block_inside_one_cover_interval
-- name    : PvsNP.aligned_block_inside_one_cover_interval
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T18:33:03.775901+00:00
-- url     : https://prove2.me/theorems/fb6064c7-8517-5571-b5b2-c6a0dc47c51f
-- title:
--   One interval of a small cover contains an entire aligned block
-- statement:
--   Partition a consecutive integer strip into equal nonempty aligned blocks. If fewer half-open integer intervals than blocks cover the strip, then a single interval in the cover contains a whole aligned block. The cover intervals may overlap.
-- source:
--   Disjoint aligned block interiors and finite endpoint counting.

import Mathlib

theorem PvsNP.aligned_block_inside_one_cover_interval {I : Type} [Fintype I]
    (origin width blocks : ℕ) (positive : 0 < width) (lower upper : I → ℕ)
    (cover : ∀ x, origin ≤ x → x < origin + width * blocks →
      ∃ i, lower i ≤ x ∧ x < upper i)
    (few : Fintype.card I < blocks) :
    ∃ j < blocks, ∃ i, lower i ≤ origin + width * j ∧
      origin + width * (j + 1) ≤ upper i := by sorry
