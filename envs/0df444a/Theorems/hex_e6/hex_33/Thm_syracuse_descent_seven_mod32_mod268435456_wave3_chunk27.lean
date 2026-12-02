-- Prove2me | Theorems.hex_e6.hex_33.Thm_syracuse_descent_seven_mod32_mod268435456_wave3_chunk27
-- name    : syracuse_descent_seven_mod32_mod268435456_wave3_chunk27
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T18:59:41.39373+00:00
-- url     : https://prove2.me/theorems/e6338ad0-c562-530e-99e3-99aab7f05bff
-- title:
--   Syracuse 15-step descent, wave 3 chunk 27 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 3 chunk 27 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_7e.hex_06.Def_syracuseSevenMod32New28Step14Wave3Chunk27Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave3_chunk27 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave3Chunk27Classes) :
    syracuseStep^[15] n < n := by sorry
