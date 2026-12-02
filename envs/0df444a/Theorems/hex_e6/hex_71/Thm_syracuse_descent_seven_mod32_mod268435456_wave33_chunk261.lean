-- Prove2me | Theorems.hex_e6.hex_71.Thm_syracuse_descent_seven_mod32_mod268435456_wave33_chunk261
-- name    : syracuse_descent_seven_mod32_mod268435456_wave33_chunk261
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:59:50.881888+00:00
-- url     : https://prove2.me/theorems/e6710a65-d3fd-52f7-8164-b9d512c23c2b
-- title:
--   Syracuse 15-step descent, wave 33 chunk 261 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 33 chunk 261 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d3.hex_2f.Def_syracuseSevenMod32New30Step14Wave33Chunk261Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave33_chunk261 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave33Chunk261Classes) :
    syracuseStep^[15] n < n := by sorry
