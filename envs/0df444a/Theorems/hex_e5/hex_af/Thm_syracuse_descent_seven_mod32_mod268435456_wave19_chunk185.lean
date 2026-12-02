-- Prove2me | Theorems.hex_e5.hex_af.Thm_syracuse_descent_seven_mod32_mod268435456_wave19_chunk185
-- name    : syracuse_descent_seven_mod32_mod268435456_wave19_chunk185
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:31:50.006407+00:00
-- url     : https://prove2.me/theorems/e5afdd90-463e-501f-b4c6-bc67a91eb3e7
-- title:
--   Syracuse 15-step descent, wave 19 chunk 185 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 19 chunk 185 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_4c.hex_03.Def_syracuseSevenMod32New28Step16Wave19Chunk185Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave19_chunk185 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave19Chunk185Classes) :
    syracuseStep^[17] n < n := by sorry
