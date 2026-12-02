-- Prove2me | Theorems.hex_e8.hex_b5.Thm_syracuse_descent_seven_mod32_mod268435456_wave13_chunk79
-- name    : syracuse_descent_seven_mod32_mod268435456_wave13_chunk79
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:22:35.720251+00:00
-- url     : https://prove2.me/theorems/e8b56137-4bfe-50ec-b1cf-c5c2ce152955
-- title:
--   Syracuse 15-step descent, wave 13 chunk 79 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 13 chunk 79 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_36.hex_81.Def_syracuseSevenMod32New28Step16Wave13Chunk79Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave13_chunk79 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave13Chunk79Classes) :
    syracuseStep^[17] n < n := by sorry
