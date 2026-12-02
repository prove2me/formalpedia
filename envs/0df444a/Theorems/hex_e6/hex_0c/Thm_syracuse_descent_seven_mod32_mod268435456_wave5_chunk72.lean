-- Prove2me | Theorems.hex_e6.hex_0c.Thm_syracuse_descent_seven_mod32_mod268435456_wave5_chunk72
-- name    : syracuse_descent_seven_mod32_mod268435456_wave5_chunk72
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:22:09.457504+00:00
-- url     : https://prove2.me/theorems/e60c68aa-6ccc-5ae3-8ecd-48dca2cbab90
-- title:
--   Syracuse 15-step descent, wave 5 chunk 72 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 5 chunk 72 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_4e.hex_a8.Def_syracuseSevenMod32New28Step14Wave5Chunk72Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave5_chunk72 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave5Chunk72Classes) :
    syracuseStep^[15] n < n := by sorry
