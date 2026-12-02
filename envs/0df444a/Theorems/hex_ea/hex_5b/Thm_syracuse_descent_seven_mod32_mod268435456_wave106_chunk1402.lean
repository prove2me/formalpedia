-- Prove2me | Theorems.hex_ea.hex_5b.Thm_syracuse_descent_seven_mod32_mod268435456_wave106_chunk1402
-- name    : syracuse_descent_seven_mod32_mod268435456_wave106_chunk1402
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:14:54.964207+00:00
-- url     : https://prove2.me/theorems/ea5b420c-48d6-5f40-a49b-6b010b2e6e8c
-- title:
--   Syracuse 15-step descent, wave 106 chunk 1402 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 106 chunk 1402 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_4f.hex_92.Def_syracuseSevenMod32New32Step18Wave106Chunk1402Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave106_chunk1402 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave106Chunk1402Classes) :
    syracuseStep^[19] n < n := by sorry
