-- Prove2me | Theorems.hex_e2.hex_c8.Thm_Helfgott_mertensBlk5_book
-- name    : Helfgott.mertensBlk5_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T08:17:25.733806+00:00
-- url     : https://prove2.me/theorems/e2c8f365-b6db-562d-9ba0-344e1a7a6058
-- title:
--   Mertens block 5: segment [402915328, 503578624)
-- statement:
--   Segment 5 of the (M) Mertens chain: on [402915328, 503578624) the Mertens function satisfies 10^6*M(n)^2 <= 326041*n for n >= 33, and the running partial sum goes from -822 to -478.
-- source:
--   Helfgott, The ternary Goldbach conjecture, arXiv:1501.05438, Appendix A (Mertens tables)

import Mathlib
import Definitions.hex_57.hex_9a.Def_RP00c

theorem Helfgott.mertensBlk5_book :
    MoebiusCert.SegGood 402915328 100663296 (-822) (-478) := by sorry
