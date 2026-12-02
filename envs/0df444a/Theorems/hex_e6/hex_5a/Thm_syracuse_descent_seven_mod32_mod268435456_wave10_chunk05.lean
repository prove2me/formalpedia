-- Prove2me | Theorems.hex_e6.hex_5a.Thm_syracuse_descent_seven_mod32_mod268435456_wave10_chunk05
-- name    : syracuse_descent_seven_mod32_mod268435456_wave10_chunk05
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:44:26.911215+00:00
-- url     : https://prove2.me/theorems/e65a71e0-c8f2-5c38-965e-0dec1b6823d9
-- title:
--   Syracuse 15-step descent, wave 10 chunk 5 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 10 chunk 5 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_42.hex_99.Def_syracuseSevenMod32New28Step16Wave10Chunk05Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave10_chunk05 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave10Chunk05Classes) :
    syracuseStep^[17] n < n := by sorry
