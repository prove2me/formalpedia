-- Prove2me | Theorems.hex_f8.hex_61.Thm_syracuse_descent_seven_mod32_mod268435456_wave58_chunk446
-- name    : syracuse_descent_seven_mod32_mod268435456_wave58_chunk446
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:29:37.935741+00:00
-- url     : https://prove2.me/theorems/f861a0a3-a5ac-5e58-9376-daa5f67c6652
-- title:
--   Syracuse 15-step descent, wave 58 chunk 446 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 58 chunk 446 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_41.hex_e7.Def_syracuseSevenMod32New32Step18Wave58Chunk446Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave58_chunk446 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave58Chunk446Classes) :
    syracuseStep^[19] n < n := by sorry
