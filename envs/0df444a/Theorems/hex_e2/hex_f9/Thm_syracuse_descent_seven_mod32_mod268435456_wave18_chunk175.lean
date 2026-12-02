-- Prove2me | Theorems.hex_e2.hex_f9.Thm_syracuse_descent_seven_mod32_mod268435456_wave18_chunk175
-- name    : syracuse_descent_seven_mod32_mod268435456_wave18_chunk175
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:19:11.433804+00:00
-- url     : https://prove2.me/theorems/e2f96a28-e294-5933-9832-848ad504e4dd
-- title:
--   Syracuse 15-step descent, wave 18 chunk 175 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 18 chunk 175 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_8c.hex_66.Def_syracuseSevenMod32New28Step16Wave18Chunk175Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave18_chunk175 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave18Chunk175Classes) :
    syracuseStep^[17] n < n := by sorry
