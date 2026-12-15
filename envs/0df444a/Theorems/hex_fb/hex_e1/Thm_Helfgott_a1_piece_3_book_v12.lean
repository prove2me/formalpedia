-- Prove2me | Theorems.hex_fb.hex_e1.Thm_Helfgott_a1_piece_3_book_v12
-- name    : Helfgott.a1_piece_3_book_v12
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-14T09:42:24.82855+00:00
-- url     : https://prove2.me/theorems/fbe12f15-cdb2-58b4-9191-2be25336689b
-- title:
--   a1_piece_3_book V12
-- statement:
--   a1_piece_3_book clean.
-- source:
--   calr3/ternary-goldbach

import Mathlib
import Definitions.hex_8f.hex_86.Def_ABCleanBridgeV12
open TernaryGoldbach.MinorArcs
open Real

namespace Helfgott

theorem a1_piece_3_book_v12 {L : ℝ} (haL : (18.3 : ℝ) ≤ L) (hLb : L ≤ 19.5) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by sorry

end Helfgott
