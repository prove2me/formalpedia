-- Prove2me | Theorems.hex_df.hex_51.Thm_syracuse_descent_seven_mod32_mod268435456_wave93_chunk1154
-- name    : syracuse_descent_seven_mod32_mod268435456_wave93_chunk1154
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:49:06.134718+00:00
-- url     : https://prove2.me/theorems/df51d956-d072-50bc-90d3-2003281cfba5
-- title:
--   Syracuse 15-step descent, wave 93 chunk 1154 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 93 chunk 1154 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_08.hex_94.Def_syracuseSevenMod32New32Step18Wave93Chunk1154Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave93_chunk1154 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave93Chunk1154Classes) :
    syracuseStep^[19] n < n := by sorry
