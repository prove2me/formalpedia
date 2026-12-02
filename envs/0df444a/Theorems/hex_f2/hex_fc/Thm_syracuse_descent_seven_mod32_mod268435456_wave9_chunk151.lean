-- Prove2me | Theorems.hex_f2.hex_fc.Thm_syracuse_descent_seven_mod32_mod268435456_wave9_chunk151
-- name    : syracuse_descent_seven_mod32_mod268435456_wave9_chunk151
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:08:43.463932+00:00
-- url     : https://prove2.me/theorems/f2fc2be8-0ce4-556c-9fa7-16fa4289eea7
-- title:
--   Syracuse 15-step descent, wave 9 chunk 151 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 9 chunk 151 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_cb.hex_78.Def_syracuseSevenMod32New28Step14Wave9Chunk151Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave9_chunk151 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave9Chunk151Classes) :
    syracuseStep^[15] n < n := by sorry
