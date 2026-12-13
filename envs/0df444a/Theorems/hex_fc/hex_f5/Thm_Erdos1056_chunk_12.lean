-- Prove2me | Theorems.hex_fc.hex_f5.Thm_Erdos1056_chunk_12
-- name    : Erdos1056.chunk_12
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:13:33.291393+00:00
-- url     : https://prove2.me/theorems/fcf5a2eb-f438-5603-8e1e-0ad92cd5140a
-- title:
--   Product of the integers in [7864256, 8912832) mod 34614961
-- statement:
--   $$\prod_{7864256 \le x < 8912832} x \equiv 20439486 \pmod{34614961}.$$
--
--   _Role:_ piece 13 of 43 of the computation behind the $k = 15$ witness for Erdős Problem 1056; the pieces cover $[1, 34394462)$ and never cross an interval boundary.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/tree/main/prove2me/erdos1056

import Definitions.hex_5f.hex_9a.Def_Erdos1056

open Finset

theorem Erdos1056.chunk_12 : (∏ x ∈ Ico 7864256 8912832, x) % 34614961 = 20439486 := by sorry
