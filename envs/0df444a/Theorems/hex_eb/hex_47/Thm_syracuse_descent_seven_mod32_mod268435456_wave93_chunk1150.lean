-- Prove2me | Theorems.hex_eb.hex_47.Thm_syracuse_descent_seven_mod32_mod268435456_wave93_chunk1150
-- name    : syracuse_descent_seven_mod32_mod268435456_wave93_chunk1150
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:49:06.046508+00:00
-- url     : https://prove2.me/theorems/eb473394-9413-5d49-a67b-6f17a8d611ad
-- title:
--   Syracuse 15-step descent, wave 93 chunk 1150 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 93 chunk 1150 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_43.hex_f0.Def_syracuseSevenMod32New32Step18Wave93Chunk1150Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave93_chunk1150 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave93Chunk1150Classes) :
    syracuseStep^[19] n < n := by sorry
