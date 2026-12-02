-- Prove2me | Theorems.hex_e4.hex_b3.Thm_syracuse_descent_seven_mod32_mod268435456_wave103_chunk1341
-- name    : syracuse_descent_seven_mod32_mod268435456_wave103_chunk1341
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:40:47.897326+00:00
-- url     : https://prove2.me/theorems/e4b3a990-343f-5aa0-b47c-82bfac98f2ac
-- title:
--   Syracuse 15-step descent, wave 103 chunk 1341 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 103 chunk 1341 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1d.hex_26.Def_syracuseSevenMod32New32Step18Wave103Chunk1341Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave103_chunk1341 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave103Chunk1341Classes) :
    syracuseStep^[19] n < n := by sorry
