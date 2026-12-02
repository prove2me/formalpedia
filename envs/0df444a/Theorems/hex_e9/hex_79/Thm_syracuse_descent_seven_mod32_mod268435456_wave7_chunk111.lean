-- Prove2me | Theorems.hex_e9.hex_79.Thm_syracuse_descent_seven_mod32_mod268435456_wave7_chunk111
-- name    : syracuse_descent_seven_mod32_mod268435456_wave7_chunk111
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:46:38.366178+00:00
-- url     : https://prove2.me/theorems/e9791c63-c754-54c4-b8c8-556993e5e003
-- title:
--   Syracuse 15-step descent, wave 7 chunk 111 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 7 chunk 111 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_81.hex_ce.Def_syracuseSevenMod32New28Step14Wave7Chunk111Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave7_chunk111 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave7Chunk111Classes) :
    syracuseStep^[15] n < n := by sorry
