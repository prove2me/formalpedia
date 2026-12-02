-- Prove2me | Theorems.hex_fa.hex_6d.Thm_syracuse_descent_seven_mod32_mod268435456_wave6_chunk90
-- name    : syracuse_descent_seven_mod32_mod268435456_wave6_chunk90
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:33:16.776975+00:00
-- url     : https://prove2.me/theorems/fa6dde3f-f403-58f4-92a0-474ad8b473d9
-- title:
--   Syracuse 15-step descent, wave 6 chunk 90 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 6 chunk 90 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a4.hex_6f.Def_syracuseSevenMod32New28Step14Wave6Chunk90Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave6_chunk90 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave6Chunk90Classes) :
    syracuseStep^[15] n < n := by sorry
