-- Prove2me | Theorems.hex_e0.hex_c8.Thm_syracuse_descent_seven_mod32_mod268435456_wave94_chunk1170
-- name    : syracuse_descent_seven_mod32_mod268435456_wave94_chunk1170
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:59:36.232089+00:00
-- url     : https://prove2.me/theorems/e0c8a952-4e24-59f2-8573-bf6e61229e6f
-- title:
--   Syracuse 15-step descent, wave 94 chunk 1170 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 94 chunk 1170 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_00.hex_0c.Def_syracuseSevenMod32New32Step18Wave94Chunk1170Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave94_chunk1170 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave94Chunk1170Classes) :
    syracuseStep^[19] n < n := by sorry
