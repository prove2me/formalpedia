-- Prove2me | Theorems.hex_ef.hex_f1.Thm_syracuse_descent_seven_mod32_mod268435456_wave99_chunk1279
-- name    : syracuse_descent_seven_mod32_mod268435456_wave99_chunk1279
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:55:37.271264+00:00
-- url     : https://prove2.me/theorems/eff12047-8ffa-4e2e-b0df-6b0dd948ca3f
-- title:
--   Syracuse 15-step descent, wave 99 chunk 1279 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 99 chunk 1279 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d2.hex_5d.Def_syracuseSevenMod32New32Step18Wave99Chunk1279Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave99_chunk1279 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave99Chunk1279Classes) :
    syracuseStep^[19] n < n := by sorry
