-- Prove2me | Theorems.hex_ff.hex_12.Thm_syracuse_descent_seven_mod32_mod268435456_wave15_chunk114
-- name    : syracuse_descent_seven_mod32_mod268435456_wave15_chunk114
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:45:28.569238+00:00
-- url     : https://prove2.me/theorems/ff12d54a-453c-51e3-a2e0-2d3732430e7f
-- title:
--   Syracuse 15-step descent, wave 15 chunk 114 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 15 chunk 114 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_03.hex_ec.Def_syracuseSevenMod32New28Step16Wave15Chunk114Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave15_chunk114 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave15Chunk114Classes) :
    syracuseStep^[17] n < n := by sorry
