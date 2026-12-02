-- Prove2me | Theorems.hex_eb.hex_a5.Thm_syracuse_descent_seven_mod32_mod268435456_wave89_chunk1079
-- name    : syracuse_descent_seven_mod32_mod268435456_wave89_chunk1079
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:05:08.691158+00:00
-- url     : https://prove2.me/theorems/eba53271-6d94-5736-a74f-c7d15c3af898
-- title:
--   Syracuse 15-step descent, wave 89 chunk 1079 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 89 chunk 1079 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_55.hex_03.Def_syracuseSevenMod32New32Step18Wave89Chunk1079Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave89_chunk1079 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave89Chunk1079Classes) :
    syracuseStep^[19] n < n := by sorry
