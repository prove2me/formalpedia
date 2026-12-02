-- Prove2me | Theorems.hex_fc.hex_45.Thm_syracuse_descent_seven_mod32_mod268435456_wave15_chunk111
-- name    : syracuse_descent_seven_mod32_mod268435456_wave15_chunk111
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:45:28.195364+00:00
-- url     : https://prove2.me/theorems/fc45206b-8145-5b0a-aa5d-753af4bfcf9c
-- title:
--   Syracuse 15-step descent, wave 15 chunk 111 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 15 chunk 111 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f3.hex_b5.Def_syracuseSevenMod32New28Step16Wave15Chunk111Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave15_chunk111 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave15Chunk111Classes) :
    syracuseStep^[17] n < n := by sorry
