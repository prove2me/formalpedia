-- Prove2me | Theorems.hex_e5.hex_88.Thm_Erdos1056_chunk_28
-- name    : Erdos1056.chunk_28
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T18:13:45.162499+00:00
-- url     : https://prove2.me/theorems/e588d648-8237-546e-ba2c-f65e42afe72f
-- title:
--   Product of the integers in [19969552, 21018128) mod 34614961
-- statement:
--   $$\prod_{19969552 \le x < 21018128} x \equiv 4186371 \pmod{34614961}.$$
--
--   _Role:_ piece 29 of 43 of the computation behind the $k = 15$ witness for Erdős Problem 1056; the pieces cover $[1, 34394462)$ and never cross an interval boundary.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/tree/main/prove2me/erdos1056

import Definitions.hex_5f.hex_9a.Def_Erdos1056

open Finset

theorem Erdos1056.chunk_28 : (∏ x ∈ Ico 19969552 21018128, x) % 34614961 = 4186371 := by sorry
