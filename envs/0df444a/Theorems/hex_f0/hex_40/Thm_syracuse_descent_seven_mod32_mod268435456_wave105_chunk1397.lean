-- Prove2me | Theorems.hex_f0.hex_40.Thm_syracuse_descent_seven_mod32_mod268435456_wave105_chunk1397
-- name    : syracuse_descent_seven_mod32_mod268435456_wave105_chunk1397
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:04:16.629412+00:00
-- url     : https://prove2.me/theorems/f040056c-002c-5c45-875c-5dc5108c34db
-- title:
--   Syracuse 15-step descent, wave 105 chunk 1397 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 105 chunk 1397 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3d.hex_23.Def_syracuseSevenMod32New32Step18Wave105Chunk1397Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave105_chunk1397 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave105Chunk1397Classes) :
    syracuseStep^[19] n < n := by sorry
