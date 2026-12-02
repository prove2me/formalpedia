-- Prove2me | Theorems.hex_e9.hex_48.Thm_syracuse_descent_seven_mod32_mod268435456_wave10_chunk20
-- name    : syracuse_descent_seven_mod32_mod268435456_wave10_chunk20
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:44:28.069418+00:00
-- url     : https://prove2.me/theorems/e948a2c5-38f0-5337-b8d3-1f5b78628599
-- title:
--   Syracuse 15-step descent, wave 10 chunk 20 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 10 chunk 20 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_42.hex_dc.Def_syracuseSevenMod32New28Step16Wave10Chunk20Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave10_chunk20 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave10Chunk20Classes) :
    syracuseStep^[17] n < n := by sorry
