-- Prove2me | Theorems.hex_fe.hex_3e.Thm_syracuse_descent_seven_mod32_mod268435456_wave41_chunk101
-- name    : syracuse_descent_seven_mod32_mod268435456_wave41_chunk101
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:30:01.291476+00:00
-- url     : https://prove2.me/theorems/fe3eec5f-877c-57f5-b8dc-fda421dbcca5
-- title:
--   Syracuse 15-step descent, wave 41 chunk 101 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 41 chunk 101 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_02.hex_51.Def_syracuseSevenMod32New32Step18Wave41Chunk101Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave41_chunk101 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave41Chunk101Classes) :
    syracuseStep^[19] n < n := by sorry
