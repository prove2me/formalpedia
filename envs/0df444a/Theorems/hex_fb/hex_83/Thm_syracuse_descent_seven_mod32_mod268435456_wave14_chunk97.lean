-- Prove2me | Theorems.hex_fb.hex_83.Thm_syracuse_descent_seven_mod32_mod268435456_wave14_chunk97
-- name    : syracuse_descent_seven_mod32_mod268435456_wave14_chunk97
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:33:41.077171+00:00
-- url     : https://prove2.me/theorems/fb834b4e-b217-54b4-8bfa-9c85c0598868
-- title:
--   Syracuse 15-step descent, wave 14 chunk 97 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 14 chunk 97 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1f.hex_56.Def_syracuseSevenMod32New28Step16Wave14Chunk97Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave14_chunk97 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave14Chunk97Classes) :
    syracuseStep^[17] n < n := by sorry
