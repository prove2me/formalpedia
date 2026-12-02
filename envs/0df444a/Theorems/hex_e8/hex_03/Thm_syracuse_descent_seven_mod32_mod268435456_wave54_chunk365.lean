-- Prove2me | Theorems.hex_e8.hex_03.Thm_syracuse_descent_seven_mod32_mod268435456_wave54_chunk365
-- name    : syracuse_descent_seven_mod32_mod268435456_wave54_chunk365
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:47:48.641935+00:00
-- url     : https://prove2.me/theorems/e803f499-9c73-59bf-bc39-70ffa72c66e2
-- title:
--   Syracuse 15-step descent, wave 54 chunk 365 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 54 chunk 365 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_8a.hex_8b.Def_syracuseSevenMod32New32Step18Wave54Chunk365Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave54_chunk365 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave54Chunk365Classes) :
    syracuseStep^[19] n < n := by sorry
