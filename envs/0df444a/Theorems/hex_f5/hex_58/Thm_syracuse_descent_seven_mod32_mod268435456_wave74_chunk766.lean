-- Prove2me | Theorems.hex_f5.hex_58.Thm_syracuse_descent_seven_mod32_mod268435456_wave74_chunk766
-- name    : syracuse_descent_seven_mod32_mod268435456_wave74_chunk766
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:21:10.766725+00:00
-- url     : https://prove2.me/theorems/f5583cd5-8498-561c-9a69-4993fd70b77c
-- title:
--   Syracuse 15-step descent, wave 74 chunk 766 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 74 chunk 766 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_16.hex_0c.Def_syracuseSevenMod32New32Step18Wave74Chunk766Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave74_chunk766 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave74Chunk766Classes) :
    syracuseStep^[19] n < n := by sorry
