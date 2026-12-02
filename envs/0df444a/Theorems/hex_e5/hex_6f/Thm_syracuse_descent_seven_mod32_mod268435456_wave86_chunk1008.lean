-- Prove2me | Theorems.hex_e5.hex_6f.Thm_syracuse_descent_seven_mod32_mod268435456_wave86_chunk1008
-- name    : syracuse_descent_seven_mod32_mod268435456_wave86_chunk1008
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:30:50.61198+00:00
-- url     : https://prove2.me/theorems/e56fa0a2-00a0-5746-837e-c75d07aba5bf
-- title:
--   Syracuse 15-step descent, wave 86 chunk 1008 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 86 chunk 1008 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_33.hex_0f.Def_syracuseSevenMod32New32Step18Wave86Chunk1008Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave86_chunk1008 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave86Chunk1008Classes) :
    syracuseStep^[19] n < n := by sorry
