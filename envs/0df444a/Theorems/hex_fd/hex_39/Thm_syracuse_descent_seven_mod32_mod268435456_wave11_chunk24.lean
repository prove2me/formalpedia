-- Prove2me | Theorems.hex_fd.hex_39.Thm_syracuse_descent_seven_mod32_mod268435456_wave11_chunk24
-- name    : syracuse_descent_seven_mod32_mod268435456_wave11_chunk24
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:57:16.102567+00:00
-- url     : https://prove2.me/theorems/fd395bc1-cf00-5a69-be9b-0ed03dfc510c
-- title:
--   Syracuse 15-step descent, wave 11 chunk 24 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 11 chunk 24 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_98.hex_a7.Def_syracuseSevenMod32New28Step16Wave11Chunk24Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave11_chunk24 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave11Chunk24Classes) :
    syracuseStep^[17] n < n := by sorry
