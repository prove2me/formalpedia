-- Prove2me | Theorems.hex_f8.hex_2c.Thm_syracuse_descent_seven_mod32_mod268435456_wave48_chunk248
-- name    : syracuse_descent_seven_mod32_mod268435456_wave48_chunk248
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:43:03.996428+00:00
-- url     : https://prove2.me/theorems/f82c6e42-ce87-5841-8bd9-387f5069a990
-- title:
--   Syracuse 15-step descent, wave 48 chunk 248 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 48 chunk 248 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_05.hex_6f.Def_syracuseSevenMod32New32Step18Wave48Chunk248Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave48_chunk248 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave48Chunk248Classes) :
    syracuseStep^[19] n < n := by sorry
