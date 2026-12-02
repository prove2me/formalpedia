-- Prove2me | Theorems.hex_fc.hex_ef.Thm_syracuse_descent_seven_mod32_mod268435456_wave17_chunk149
-- name    : syracuse_descent_seven_mod32_mod268435456_wave17_chunk149
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:07:54.985994+00:00
-- url     : https://prove2.me/theorems/fcef5347-816b-5fba-83de-45c1ef1019c3
-- title:
--   Syracuse 15-step descent, wave 17 chunk 149 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 17 chunk 149 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_77.hex_b6.Def_syracuseSevenMod32New28Step16Wave17Chunk149Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave17_chunk149 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave17Chunk149Classes) :
    syracuseStep^[17] n < n := by sorry
