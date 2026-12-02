-- Prove2me | Theorems.hex_ee.hex_14.Thm_syracuse_descent_seven_mod32_mod268435456_wave9_chunk141
-- name    : syracuse_descent_seven_mod32_mod268435456_wave9_chunk141
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:08:41.979976+00:00
-- url     : https://prove2.me/theorems/ee148c3f-4b18-5aa8-b1c8-a153e19bba13
-- title:
--   Syracuse 15-step descent, wave 9 chunk 141 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 9 chunk 141 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_96.hex_d9.Def_syracuseSevenMod32New28Step14Wave9Chunk141Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave9_chunk141 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave9Chunk141Classes) :
    syracuseStep^[15] n < n := by sorry
