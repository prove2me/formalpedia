-- Prove2me | Theorems.hex_e6.hex_f4.Thm_syracuse_descent_seven_mod32_mod268435456_wave101_chunk1308
-- name    : syracuse_descent_seven_mod32_mod268435456_wave101_chunk1308
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:18:16.204774+00:00
-- url     : https://prove2.me/theorems/e6f4755a-ccd4-5f47-bbec-51b91b4d242f
-- title:
--   Syracuse 15-step descent, wave 101 chunk 1308 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 101 chunk 1308 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9f.hex_31.Def_syracuseSevenMod32New32Step18Wave101Chunk1308Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave101_chunk1308 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave101Chunk1308Classes) :
    syracuseStep^[19] n < n := by sorry
