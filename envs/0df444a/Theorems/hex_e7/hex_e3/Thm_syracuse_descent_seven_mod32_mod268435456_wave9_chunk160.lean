-- Prove2me | Theorems.hex_e7.hex_e3.Thm_syracuse_descent_seven_mod32_mod268435456_wave9_chunk160
-- name    : syracuse_descent_seven_mod32_mod268435456_wave9_chunk160
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:08:43.375016+00:00
-- url     : https://prove2.me/theorems/e7e39712-7dc8-52cc-8703-7ed72cf3f15d
-- title:
--   Syracuse 15-step descent, wave 9 chunk 160 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 9 chunk 160 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_2a.hex_69.Def_syracuseSevenMod32New28Step14Wave9Chunk160Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave9_chunk160 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave9Chunk160Classes) :
    syracuseStep^[15] n < n := by sorry
