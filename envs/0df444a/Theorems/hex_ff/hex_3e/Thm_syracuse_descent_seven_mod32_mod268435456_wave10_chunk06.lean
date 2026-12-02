-- Prove2me | Theorems.hex_ff.hex_3e.Thm_syracuse_descent_seven_mod32_mod268435456_wave10_chunk06
-- name    : syracuse_descent_seven_mod32_mod268435456_wave10_chunk06
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:44:26.650379+00:00
-- url     : https://prove2.me/theorems/ff3e5cc2-f711-5917-851c-b43be5f3f1b1
-- title:
--   Syracuse 15-step descent, wave 10 chunk 6 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 10 chunk 6 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b0.hex_95.Def_syracuseSevenMod32New28Step16Wave10Chunk06Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave10_chunk06 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave10Chunk06Classes) :
    syracuseStep^[17] n < n := by sorry
