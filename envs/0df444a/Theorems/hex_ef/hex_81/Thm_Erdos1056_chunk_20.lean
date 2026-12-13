-- Prove2me | Theorems.hex_ef.hex_81.Thm_Erdos1056_chunk_20
-- name    : Erdos1056.chunk_20
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:13:39.212874+00:00
-- url     : https://prove2.me/theorems/ef81256e-31fd-5010-b072-c677f2514121
-- title:
--   Product of the integers in [13849368, 14897944) mod 34614961
-- statement:
--   $$\prod_{13849368 \le x < 14897944} x \equiv 13361545 \pmod{34614961}.$$
--
--   _Role:_ piece 21 of 43 of the computation behind the $k = 15$ witness for Erdős Problem 1056; the pieces cover $[1, 34394462)$ and never cross an interval boundary.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/tree/main/prove2me/erdos1056

import Definitions.hex_5f.hex_9a.Def_Erdos1056

open Finset

theorem Erdos1056.chunk_20 : (∏ x ∈ Ico 13849368 14897944, x) % 34614961 = 13361545 := by sorry
