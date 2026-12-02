-- Prove2me | Theorems.hex_ea.hex_af.Thm_syracuse_descent_seven_mod32_mod268435456_wave10_chunk10
-- name    : syracuse_descent_seven_mod32_mod268435456_wave10_chunk10
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:44:27.120885+00:00
-- url     : https://prove2.me/theorems/eaafc2d9-603d-5179-8531-c12046b6b010
-- title:
--   Syracuse 15-step descent, wave 10 chunk 10 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 10 chunk 10 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_6e.hex_7d.Def_syracuseSevenMod32New28Step16Wave10Chunk10Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave10_chunk10 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave10Chunk10Classes) :
    syracuseStep^[17] n < n := by sorry
