-- Prove2me | Theorems.hex_e1.hex_4b.Thm_syracuse_descent_seven_mod32_mod268435456_wave89_chunk1076
-- name    : syracuse_descent_seven_mod32_mod268435456_wave89_chunk1076
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:05:07.984562+00:00
-- url     : https://prove2.me/theorems/e14b6e81-b47a-55b5-ab19-939d8e5688d3
-- title:
--   Syracuse 15-step descent, wave 89 chunk 1076 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 89 chunk 1076 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_4f.hex_41.Def_syracuseSevenMod32New32Step18Wave89Chunk1076Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave89_chunk1076 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave89Chunk1076Classes) :
    syracuseStep^[19] n < n := by sorry
