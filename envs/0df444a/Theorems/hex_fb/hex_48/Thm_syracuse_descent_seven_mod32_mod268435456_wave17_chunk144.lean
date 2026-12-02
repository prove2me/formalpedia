-- Prove2me | Theorems.hex_fb.hex_48.Thm_syracuse_descent_seven_mod32_mod268435456_wave17_chunk144
-- name    : syracuse_descent_seven_mod32_mod268435456_wave17_chunk144
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:07:55.005756+00:00
-- url     : https://prove2.me/theorems/fb488c9b-6c4c-5176-8b4a-54d2cbed8b36
-- title:
--   Syracuse 15-step descent, wave 17 chunk 144 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 17 chunk 144 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3d.hex_d6.Def_syracuseSevenMod32New28Step16Wave17Chunk144Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave17_chunk144 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave17Chunk144Classes) :
    syracuseStep^[17] n < n := by sorry
