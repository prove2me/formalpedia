-- Prove2me | Theorems.hex_e4.hex_24.Thm_PvsNP_large_odd_stride_distinguishes_sampled_blocks
-- name    : PvsNP.large_odd_stride_distinguishes_sampled_blocks
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T17:16:23.662028+00:00
-- url     : https://prove2.me/theorems/e42435ad-441f-50c1-ad2f-9514b73c36b0
-- title:
--   Sampling a middle-digit marker at a large odd stride distinguishes every block
-- statement:
--   For a positive radix, a periodic tape marks exactly the positions whose middle radix digit is zero. Sample the tape at stride radix plus one, grouping time into radix consecutive blocks of radix positions. These sampled blocks are pairwise distinct.
-- source:
--   An explicit radix-shear construction for sampled compressed tapes.

import Mathlib

theorem PvsNP.large_odd_stride_distinguishes_sampled_blocks {radix : ℕ} (positive : 0 < radix) :
    Function.Injective (fun x : Fin radix => fun y : Fin radix =>
      decide (((radix + 1) * (x.val * radix + y.val)) / radix % radix = 0)) := by sorry
