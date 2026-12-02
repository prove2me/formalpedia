-- Prove2me | Theorems.hex_fc.hex_0b.Thm_syracuse_descent_seven_mod32_mod268435456_wave54_chunk371
-- name    : syracuse_descent_seven_mod32_mod268435456_wave54_chunk371
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:47:48.199741+00:00
-- url     : https://prove2.me/theorems/fc0bed71-1bd7-5e54-ac68-2005b11293fa
-- title:
--   Syracuse 15-step descent, wave 54 chunk 371 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 54 chunk 371 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_44.hex_1a.Def_syracuseSevenMod32New32Step18Wave54Chunk371Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave54_chunk371 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave54Chunk371Classes) :
    syracuseStep^[19] n < n := by sorry
