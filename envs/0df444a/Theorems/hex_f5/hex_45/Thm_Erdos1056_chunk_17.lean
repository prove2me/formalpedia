-- Prove2me | Theorems.hex_f5.hex_45.Thm_Erdos1056_chunk_17
-- name    : Erdos1056.chunk_17
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:13:34.157381+00:00
-- url     : https://prove2.me/theorems/f545aed3-ce21-50ee-b634-d987fb1523b6
-- title:
--   Product of the integers in [11684542, 12733118) mod 34614961
-- statement:
--   $$\prod_{11684542 \le x < 12733118} x \equiv 24340749 \pmod{34614961}.$$
--
--   _Role:_ piece 18 of 43 of the computation behind the $k = 15$ witness for Erdős Problem 1056; the pieces cover $[1, 34394462)$ and never cross an interval boundary.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/tree/main/prove2me/erdos1056

import Definitions.hex_5f.hex_9a.Def_Erdos1056

open Finset

theorem Erdos1056.chunk_17 : (∏ x ∈ Ico 11684542 12733118, x) % 34614961 = 24340749 := by sorry
