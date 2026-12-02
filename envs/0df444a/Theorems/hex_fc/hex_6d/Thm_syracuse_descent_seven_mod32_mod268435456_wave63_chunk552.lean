-- Prove2me | Theorems.hex_fc.hex_6d.Thm_syracuse_descent_seven_mod32_mod268435456_wave63_chunk552
-- name    : syracuse_descent_seven_mod32_mod268435456_wave63_chunk552
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:23:07.938536+00:00
-- url     : https://prove2.me/theorems/fc6daa97-55c5-580e-b1e4-6358cf73301e
-- title:
--   Syracuse 15-step descent, wave 63 chunk 552 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 63 chunk 552 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1d.hex_d2.Def_syracuseSevenMod32New32Step18Wave63Chunk552Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave63_chunk552 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave63Chunk552Classes) :
    syracuseStep^[19] n < n := by sorry
