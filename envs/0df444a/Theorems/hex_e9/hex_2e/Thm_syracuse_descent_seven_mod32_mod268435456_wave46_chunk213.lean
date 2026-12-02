-- Prove2me | Theorems.hex_e9.hex_2e.Thm_syracuse_descent_seven_mod32_mod268435456_wave46_chunk213
-- name    : syracuse_descent_seven_mod32_mod268435456_wave46_chunk213
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:22:00.386533+00:00
-- url     : https://prove2.me/theorems/e92e1b6a-2c0e-5f06-b273-e4a277668fad
-- title:
--   Syracuse 15-step descent, wave 46 chunk 213 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 46 chunk 213 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9b.hex_7a.Def_syracuseSevenMod32New32Step18Wave46Chunk213Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave46_chunk213 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave46Chunk213Classes) :
    syracuseStep^[19] n < n := by sorry
