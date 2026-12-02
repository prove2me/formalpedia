-- Prove2me | Theorems.hex_e2.hex_dd.Thm_syracuse_descent_seven_mod32_mod268435456_wave34_chunk294
-- name    : syracuse_descent_seven_mod32_mod268435456_wave34_chunk294
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:11:02.858489+00:00
-- url     : https://prove2.me/theorems/e2ddc8b7-cf43-5f89-8e0b-4bf78675ff09
-- title:
--   Syracuse 15-step descent, wave 34 chunk 294 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 34 chunk 294 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_8b.hex_3a.Def_syracuseSevenMod32New30Step14Wave34Chunk294Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave34_chunk294 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave34Chunk294Classes) :
    syracuseStep^[15] n < n := by sorry
