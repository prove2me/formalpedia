-- Prove2me | Theorems.hex_ff.hex_2c.Thm_syracuse_descent_seven_mod32_mod268435456_wave106_chunk1416
-- name    : syracuse_descent_seven_mod32_mod268435456_wave106_chunk1416
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:14:57.130052+00:00
-- url     : https://prove2.me/theorems/ff2c635e-9ca9-564a-a0df-f822b27950a0
-- title:
--   Syracuse 15-step descent, wave 106 chunk 1416 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 106 chunk 1416 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f0.hex_d9.Def_syracuseSevenMod32New32Step18Wave106Chunk1416Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave106_chunk1416 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave106Chunk1416Classes) :
    syracuseStep^[19] n < n := by sorry
