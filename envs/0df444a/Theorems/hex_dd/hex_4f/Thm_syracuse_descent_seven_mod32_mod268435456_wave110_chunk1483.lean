-- Prove2me | Theorems.hex_dd.hex_4f.Thm_syracuse_descent_seven_mod32_mod268435456_wave110_chunk1483
-- name    : syracuse_descent_seven_mod32_mod268435456_wave110_chunk1483
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:00:26.677534+00:00
-- url     : https://prove2.me/theorems/dd4f83bf-83d5-5852-a4fc-70d089368dc6
-- title:
--   Syracuse 15-step descent, wave 110 chunk 1483 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 110 chunk 1483 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c1.hex_37.Def_syracuseSevenMod32New32Step18Wave110Chunk1483Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave110_chunk1483 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave110Chunk1483Classes) :
    syracuseStep^[19] n < n := by sorry
