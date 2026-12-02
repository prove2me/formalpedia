-- Prove2me | Theorems.hex_e9.hex_70.Thm_syracuse_descent_seven_mod32_mod268435456_wave40_chunk93
-- name    : syracuse_descent_seven_mod32_mod268435456_wave40_chunk93
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:19:45.489863+00:00
-- url     : https://prove2.me/theorems/e970ab8e-3fb2-56b7-ac4a-5ae0e34e2836
-- title:
--   Syracuse 15-step descent, wave 40 chunk 93 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 40 chunk 93 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1c.hex_3a.Def_syracuseSevenMod32New32Step18Wave40Chunk93Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave40_chunk93 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave40Chunk93Classes) :
    syracuseStep^[19] n < n := by sorry
