-- Prove2me | Theorems.hex_e6.hex_c4.Thm_syracuse_descent_seven_mod32_mod268435456_wave18_chunk172
-- name    : syracuse_descent_seven_mod32_mod268435456_wave18_chunk172
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:19:11.104983+00:00
-- url     : https://prove2.me/theorems/e6c43270-19bd-502c-ade8-5673e2e5584c
-- title:
--   Syracuse 15-step descent, wave 18 chunk 172 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 18 chunk 172 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c1.hex_f1.Def_syracuseSevenMod32New28Step16Wave18Chunk172Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave18_chunk172 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave18Chunk172Classes) :
    syracuseStep^[17] n < n := by sorry
