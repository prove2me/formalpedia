-- Prove2me | Theorems.hex_f1.hex_a6.Thm_syracuse_descent_seven_mod32_mod268435456_wave10_chunk01
-- name    : syracuse_descent_seven_mod32_mod268435456_wave10_chunk01
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:44:26.339262+00:00
-- url     : https://prove2.me/theorems/f1a67de6-d9af-5b4b-93c5-3d3261994b1f
-- title:
--   Syracuse 15-step descent, wave 10 chunk 1 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 10 chunk 1 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a8.hex_3e.Def_syracuseSevenMod32New28Step16Wave10Chunk01Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave10_chunk01 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave10Chunk01Classes) :
    syracuseStep^[17] n < n := by sorry
