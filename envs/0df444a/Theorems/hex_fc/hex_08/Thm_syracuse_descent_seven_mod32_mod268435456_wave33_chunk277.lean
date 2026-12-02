-- Prove2me | Theorems.hex_fc.hex_08.Thm_syracuse_descent_seven_mod32_mod268435456_wave33_chunk277
-- name    : syracuse_descent_seven_mod32_mod268435456_wave33_chunk277
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:59:53.782156+00:00
-- url     : https://prove2.me/theorems/fc08ad1e-c2b7-5153-af4a-4e15501673d0
-- title:
--   Syracuse 15-step descent, wave 33 chunk 277 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 33 chunk 277 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_6e.hex_ed.Def_syracuseSevenMod32New30Step14Wave33Chunk277Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave33_chunk277 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave33Chunk277Classes) :
    syracuseStep^[15] n < n := by sorry
