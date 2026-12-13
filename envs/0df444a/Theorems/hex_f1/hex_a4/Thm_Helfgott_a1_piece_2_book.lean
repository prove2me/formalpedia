-- Prove2me | Theorems.hex_f1.hex_a4.Thm_Helfgott_a1_piece_2_book
-- name    : Helfgott.a1_piece_2_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T05:15:22.493671+00:00
-- url     : https://prove2.me/theorems/f1a41082-8e18-538f-9cf6-af8c886e2e50
-- title:
--   a1 numerical certificate piece 2 (17.3 <= L <= 18.3).
-- statement:
--   a1 numerical certificate piece 2 (17.3 <= L <= 18.3).
-- source:
--   Helfgott arXiv:1501.05438 Sec 6.3.2; TG29b/TG30d definition packages.

import Mathlib
import Definitions.hex_2a.hex_6d.Def_TG29b
open TernaryGoldbach.MinorArcs
open Real

namespace Helfgott

theorem a1_piece_2_book {L : ℝ} (haL : (17.3 : ℝ) ≤ L) (hLb : L ≤ 18.3) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by sorry

end Helfgott
