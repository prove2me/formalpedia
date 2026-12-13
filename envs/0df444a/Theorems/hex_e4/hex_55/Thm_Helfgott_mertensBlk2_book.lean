-- Prove2me | Theorems.hex_e4.hex_55.Thm_Helfgott_mertensBlk2_book
-- name    : Helfgott.mertensBlk2_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T08:17:25.830294+00:00
-- url     : https://prove2.me/theorems/e4555d98-c08f-5ae4-bfb0-0f4843aa296c
-- title:
--   Mertens block 2: segment [100925440, 201588736)
-- statement:
--   Segment 2 of the (M) Mertens chain: on [100925440, 201588736) the Mertens function satisfies 10^6*M(n)^2 <= 326041*n for n >= 33, and the running partial sum goes from 2048 to -188.
-- source:
--   Helfgott, The ternary Goldbach conjecture, arXiv:1501.05438, Appendix A (Mertens tables)

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c

theorem Helfgott.mertensBlk2_book :
    MoebiusCert.SegGood 100925440 100663296 (2048) (-188) := by sorry
