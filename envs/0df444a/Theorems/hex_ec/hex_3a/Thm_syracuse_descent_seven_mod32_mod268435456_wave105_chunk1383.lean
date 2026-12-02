-- Prove2me | Theorems.hex_ec.hex_3a.Thm_syracuse_descent_seven_mod32_mod268435456_wave105_chunk1383
-- name    : syracuse_descent_seven_mod32_mod268435456_wave105_chunk1383
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:04:14.703157+00:00
-- url     : https://prove2.me/theorems/ec3a2192-10c1-578f-873b-ec5169e522bf
-- title:
--   Syracuse 15-step descent, wave 105 chunk 1383 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 105 chunk 1383 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_68.hex_80.Def_syracuseSevenMod32New32Step18Wave105Chunk1383Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave105_chunk1383 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave105Chunk1383Classes) :
    syracuseStep^[19] n < n := by sorry
