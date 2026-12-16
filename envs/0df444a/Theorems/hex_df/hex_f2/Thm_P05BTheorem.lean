-- Prove2me | Theorems.hex_df.hex_f2.Thm_P05BTheorem
-- name    : P05BTheorem
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-16T00:05:05.828085+00:00
-- url     : https://prove2.me/theorems/dff2fee0-b964-5135-b837-40c69962a19f
-- title:
--   Accumulated total variation under approximate finite memory
-- statement:
--   For two finite sequential laws started from a common history distribution, choose arbitrary history summaries at each time. Their total variation is bounded by the sum of both expected one-step memory defects, the total variation of each summary-and-symbol marginal pair, and that of each summary marginal pair. Null summaries need no canonical conditional law.
-- source:
--   P05, 20261206T132900Z.

import Definitions.hex_1c.hex_e2.Def_P05BResult

theorem P05BTheorem : P05B.GlobalTVBound := by sorry
