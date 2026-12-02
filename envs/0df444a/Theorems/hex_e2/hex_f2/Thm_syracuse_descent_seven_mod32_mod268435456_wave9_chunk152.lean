-- Prove2me | Theorems.hex_e2.hex_f2.Thm_syracuse_descent_seven_mod32_mod268435456_wave9_chunk152
-- name    : syracuse_descent_seven_mod32_mod268435456_wave9_chunk152
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:08:42.83005+00:00
-- url     : https://prove2.me/theorems/e2f2907c-e59d-5d10-8181-f48857903d0b
-- title:
--   Syracuse 15-step descent, wave 9 chunk 152 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 9 chunk 152 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_5a.hex_2b.Def_syracuseSevenMod32New28Step14Wave9Chunk152Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave9_chunk152 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave9Chunk152Classes) :
    syracuseStep^[15] n < n := by sorry
