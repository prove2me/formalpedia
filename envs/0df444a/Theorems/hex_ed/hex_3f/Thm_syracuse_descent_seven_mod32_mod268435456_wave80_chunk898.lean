-- Prove2me | Theorems.hex_ed.hex_3f.Thm_syracuse_descent_seven_mod32_mod268435456_wave80_chunk898
-- name    : syracuse_descent_seven_mod32_mod268435456_wave80_chunk898
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:25:01.316869+00:00
-- url     : https://prove2.me/theorems/ed3fa154-d50b-53cc-b269-2c0f0ca8b485
-- title:
--   Syracuse 15-step descent, wave 80 chunk 898 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 80 chunk 898 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c6.hex_e2.Def_syracuseSevenMod32New32Step18Wave80Chunk898Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave80_chunk898 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave80Chunk898Classes) :
    syracuseStep^[19] n < n := by sorry
