-- Prove2me | Theorems.hex_e8.hex_23.Thm_syracuse_descent_seven_mod32_mod268435456_wave4_chunk55
-- name    : syracuse_descent_seven_mod32_mod268435456_wave4_chunk55
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:11:16.198468+00:00
-- url     : https://prove2.me/theorems/e8234b61-4335-5b63-b8b3-ecd1ae94073a
-- title:
--   Syracuse 15-step descent, wave 4 chunk 55 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 4 chunk 55 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_67.hex_92.Def_syracuseSevenMod32New28Step14Wave4Chunk55Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave4_chunk55 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave4Chunk55Classes) :
    syracuseStep^[15] n < n := by sorry
