-- Prove2me | Theorems.hex_f9.hex_1c.Thm_syracuse_descent_seven_mod32_mod268435456_wave18_chunk177
-- name    : syracuse_descent_seven_mod32_mod268435456_wave18_chunk177
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:19:11.647166+00:00
-- url     : https://prove2.me/theorems/f91cc8a2-24b4-5ed9-8430-73cd9226a760
-- title:
--   Syracuse 15-step descent, wave 18 chunk 177 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 18 chunk 177 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3b.hex_8d.Def_syracuseSevenMod32New28Step16Wave18Chunk177Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave18_chunk177 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave18Chunk177Classes) :
    syracuseStep^[17] n < n := by sorry
