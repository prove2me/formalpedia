-- Prove2me | Theorems.hex_f3.hex_41.Thm_syracuse_descent_seven_mod32_mod268435456_wave48_chunk247
-- name    : syracuse_descent_seven_mod32_mod268435456_wave48_chunk247
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:43:03.10345+00:00
-- url     : https://prove2.me/theorems/f341a955-8a7a-59b9-b5c9-67aedfa61260
-- title:
--   Syracuse 15-step descent, wave 48 chunk 247 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 48 chunk 247 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e1.hex_f4.Def_syracuseSevenMod32New32Step18Wave48Chunk247Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave48_chunk247 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave48Chunk247Classes) :
    syracuseStep^[19] n < n := by sorry
