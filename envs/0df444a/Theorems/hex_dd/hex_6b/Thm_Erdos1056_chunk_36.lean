-- Prove2me | Theorems.hex_dd.hex_6b.Thm_Erdos1056_chunk_36
-- name    : Erdos1056.chunk_36
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:13:51.267354+00:00
-- url     : https://prove2.me/theorems/dd6bbed4-609a-5732-a723-b7ac487d7010
-- title:
--   Product of the integers in [27956973, 29005549) mod 34614961
-- statement:
--   $$\prod_{27956973 \le x < 29005549} x \equiv 11607184 \pmod{34614961}.$$
--
--   _Role:_ piece 37 of 43 of the computation behind the $k = 15$ witness for Erdős Problem 1056; the pieces cover $[1, 34394462)$ and never cross an interval boundary.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/tree/main/prove2me/erdos1056

import Definitions.hex_5f.hex_9a.Def_Erdos1056

open Finset

theorem Erdos1056.chunk_36 : (∏ x ∈ Ico 27956973 29005549, x) % 34614961 = 11607184 := by sorry
