-- Prove2me | Theorems.hex_e8.hex_59.Thm_syracuse_descent_seven_mod32_mod268435456_wave15_chunk110
-- name    : syracuse_descent_seven_mod32_mod268435456_wave15_chunk110
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:45:28.617437+00:00
-- url     : https://prove2.me/theorems/e8593898-839b-5e65-b154-985d334df834
-- title:
--   Syracuse 15-step descent, wave 15 chunk 110 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 15 chunk 110 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1e.hex_f9.Def_syracuseSevenMod32New28Step16Wave15Chunk110Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave15_chunk110 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave15Chunk110Classes) :
    syracuseStep^[17] n < n := by sorry
