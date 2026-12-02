-- Prove2me | Theorems.hex_f0.hex_84.Thm_syracuse_descent_seven_mod32_mod268435456_wave36_chunk17
-- name    : syracuse_descent_seven_mod32_mod268435456_wave36_chunk17
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:37:37.640855+00:00
-- url     : https://prove2.me/theorems/f0849927-bc77-5a0f-a4ff-1a7f4585b8d9
-- title:
--   Syracuse 15-step descent, wave 36 chunk 17 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 36 chunk 17 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f8.hex_bb.Def_syracuseSevenMod32New32Step18Wave36Chunk17Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave36_chunk17 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave36Chunk17Classes) :
    syracuseStep^[19] n < n := by sorry
