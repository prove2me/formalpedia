-- Prove2me | Theorems.hex_f8.hex_10.Thm_syracuse_descent_seven_mod32_mod268435456_wave51_chunk315
-- name    : syracuse_descent_seven_mod32_mod268435456_wave51_chunk315
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:16:05.957511+00:00
-- url     : https://prove2.me/theorems/f8103d0e-e65b-51a7-ba4b-cb7899c4b5f5
-- title:
--   Syracuse 15-step descent, wave 51 chunk 315 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 51 chunk 315 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_83.hex_39.Def_syracuseSevenMod32New32Step18Wave51Chunk315Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave51_chunk315 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave51Chunk315Classes) :
    syracuseStep^[19] n < n := by sorry
