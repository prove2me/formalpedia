-- Prove2me | Theorems.hex_e7.hex_0b.Thm_syracuse_descent_seven_mod32_mod268435456_wave17_chunk159
-- name    : syracuse_descent_seven_mod32_mod268435456_wave17_chunk159
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:07:56.124864+00:00
-- url     : https://prove2.me/theorems/e70b8bb6-2239-516e-9f92-41e6cdfc39e9
-- title:
--   Syracuse 15-step descent, wave 17 chunk 159 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 17 chunk 159 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_26.hex_16.Def_syracuseSevenMod32New28Step16Wave17Chunk159Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave17_chunk159 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave17Chunk159Classes) :
    syracuseStep^[17] n < n := by sorry
