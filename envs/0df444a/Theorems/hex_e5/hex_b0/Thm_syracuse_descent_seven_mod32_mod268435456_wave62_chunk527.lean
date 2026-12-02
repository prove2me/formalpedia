-- Prove2me | Theorems.hex_e5.hex_b0.Thm_syracuse_descent_seven_mod32_mod268435456_wave62_chunk527
-- name    : syracuse_descent_seven_mod32_mod268435456_wave62_chunk527
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:12:42.288538+00:00
-- url     : https://prove2.me/theorems/e5b04b51-c5b8-52fd-862b-010e2fe1b220
-- title:
--   Syracuse 15-step descent, wave 62 chunk 527 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 62 chunk 527 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a5.hex_42.Def_syracuseSevenMod32New32Step18Wave62Chunk527Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave62_chunk527 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave62Chunk527Classes) :
    syracuseStep^[19] n < n := by sorry
