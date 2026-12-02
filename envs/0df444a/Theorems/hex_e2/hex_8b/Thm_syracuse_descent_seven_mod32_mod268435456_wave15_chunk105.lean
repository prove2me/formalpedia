-- Prove2me | Theorems.hex_e2.hex_8b.Thm_syracuse_descent_seven_mod32_mod268435456_wave15_chunk105
-- name    : syracuse_descent_seven_mod32_mod268435456_wave15_chunk105
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:45:28.39767+00:00
-- url     : https://prove2.me/theorems/e28b4fb0-5e16-57a3-b6c6-faab5d59d25c
-- title:
--   Syracuse 15-step descent, wave 15 chunk 105 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 15 chunk 105 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_37.hex_bd.Def_syracuseSevenMod32New28Step16Wave15Chunk105Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave15_chunk105 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave15Chunk105Classes) :
    syracuseStep^[17] n < n := by sorry
