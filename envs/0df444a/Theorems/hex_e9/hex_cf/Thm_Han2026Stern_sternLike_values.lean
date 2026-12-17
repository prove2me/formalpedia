-- Prove2me | Theorems.hex_e9.hex_cf.Thm_Han2026Stern_sternLike_values
-- name    : Han2026Stern.sternLike_values
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T07:44:47.406684+00:00
-- url     : https://prove2.me/theorems/e9cfa4db-b7f0-5cd3-a0ba-53b6e60fb243
-- title:
--   The first 10 coefficients of G_1 are 1, 0, -1, -2, -1, 0, -1, 2, 1, 4
-- statement:
--   g(0..9) = 1, 0, -1, -2, -1, 0, -1, 2, 1, 4, as in the expansion at the start of Section 4.
-- source:
--   G.-N. Han, Nonvanishing of the Hankel determinants of Stern's diatomic sequence, arXiv:2612.26228 (2026), Section 4, expansion of G_1

import Definitions.hex_84.hex_07.Def_Han2026Stern_Defs
import Mathlib

namespace Han2026Stern

open Polynomial

theorem sternLike_values :
    (List.range 10).map sternLike = [1, 0, -1, -2, -1, 0, -1, 2, 1, 4] := by
  sorry

end Han2026Stern
