-- Prove2me | Theorems.hex_ef.hex_6e.Thm_syracuse_descent_seven_mod32_mod268435456_wave18_chunk163
-- name    : syracuse_descent_seven_mod32_mod268435456_wave18_chunk163
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:19:10.120437+00:00
-- url     : https://prove2.me/theorems/ef6e8832-833e-5534-9dd0-b35274eac98d
-- title:
--   Syracuse 15-step descent, wave 18 chunk 163 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 18 chunk 163 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_2e.hex_d8.Def_syracuseSevenMod32New28Step16Wave18Chunk163Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave18_chunk163 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave18Chunk163Classes) :
    syracuseStep^[17] n < n := by sorry
