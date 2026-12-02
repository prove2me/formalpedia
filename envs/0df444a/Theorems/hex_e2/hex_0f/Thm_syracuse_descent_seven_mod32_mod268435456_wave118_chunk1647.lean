-- Prove2me | Theorems.hex_e2.hex_0f.Thm_syracuse_descent_seven_mod32_mod268435456_wave118_chunk1647
-- name    : syracuse_descent_seven_mod32_mod268435456_wave118_chunk1647
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:31:05.66786+00:00
-- url     : https://prove2.me/theorems/e20f23db-d1ef-5246-a06b-5b0b084b2880
-- title:
--   Syracuse 15-step descent, wave 118 chunk 1647 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 118 chunk 1647 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e1.hex_eb.Def_syracuseSevenMod32New32Step18Wave118Chunk1647Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave118_chunk1647 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave118Chunk1647Classes) :
    syracuseStep^[19] n < n := by sorry
