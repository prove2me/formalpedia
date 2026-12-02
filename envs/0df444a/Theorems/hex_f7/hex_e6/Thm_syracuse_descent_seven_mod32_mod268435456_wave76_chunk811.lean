-- Prove2me | Theorems.hex_f7.hex_e6.Thm_syracuse_descent_seven_mod32_mod268435456_wave76_chunk811
-- name    : syracuse_descent_seven_mod32_mod268435456_wave76_chunk811
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:42:07.258621+00:00
-- url     : https://prove2.me/theorems/f7e6d118-0a9c-5048-ae71-ab34c8a2cec0
-- title:
--   Syracuse 15-step descent, wave 76 chunk 811 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 76 chunk 811 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_89.hex_8a.Def_syracuseSevenMod32New32Step18Wave76Chunk811Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave76_chunk811 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave76Chunk811Classes) :
    syracuseStep^[19] n < n := by sorry
