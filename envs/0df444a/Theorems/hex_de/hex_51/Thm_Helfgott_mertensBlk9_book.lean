-- Prove2me | Theorems.hex_de.hex_51.Thm_Helfgott_mertensBlk9_book
-- name    : Helfgott.mertensBlk9_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T08:16:45.696621+00:00
-- url     : https://prove2.me/theorems/de514bc9-1b37-5b40-8cb9-7605e95b33b9
-- title:
--   Mertens block 9: segment [805568512, 906231808)
-- statement:
--   Segment 9 of the (M) Mertens chain: on the interval [805568512, 906231808) the Mertens function stays below the threshold 10^6*M(n)^2 <= 326041*n for n >= 33, and the partial sum moves from 333 to 9172. Blocks of four tabulated segments keep each machine check inside one verification process.
-- source:
--   Helfgott, The ternary Goldbach conjecture, arXiv:1501.05438, Appendix A (Mertens tables)

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c

theorem Helfgott.mertensBlk9_book :
    MoebiusCert.SegGood 805568512 100663296 333 9172 := by sorry
