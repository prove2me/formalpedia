-- Prove2me | Theorems.hex_e3.hex_51.Thm_syracuse_descent_seven_mod32_mod268435456_wave3_chunk38
-- name    : syracuse_descent_seven_mod32_mod268435456_wave3_chunk38
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T18:59:41.893023+00:00
-- url     : https://prove2.me/theorems/e351dcd4-488a-50d0-a720-feffb9d44f8d
-- title:
--   Syracuse 15-step descent, wave 3 chunk 38 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 3 chunk 38 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9d.hex_fa.Def_syracuseSevenMod32New28Step14Wave3Chunk38Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave3_chunk38 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave3Chunk38Classes) :
    syracuseStep^[15] n < n := by sorry
