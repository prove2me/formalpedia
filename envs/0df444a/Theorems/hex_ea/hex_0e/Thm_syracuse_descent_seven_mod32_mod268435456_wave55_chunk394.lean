-- Prove2me | Theorems.hex_ea.hex_0e.Thm_syracuse_descent_seven_mod32_mod268435456_wave55_chunk394
-- name    : syracuse_descent_seven_mod32_mod268435456_wave55_chunk394
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:58:16.187098+00:00
-- url     : https://prove2.me/theorems/ea0e867b-0b00-59c4-8aae-499b86866af7
-- title:
--   Syracuse 15-step descent, wave 55 chunk 394 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 55 chunk 394 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c7.hex_18.Def_syracuseSevenMod32New32Step18Wave55Chunk394Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave55_chunk394 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave55Chunk394Classes) :
    syracuseStep^[19] n < n := by sorry
