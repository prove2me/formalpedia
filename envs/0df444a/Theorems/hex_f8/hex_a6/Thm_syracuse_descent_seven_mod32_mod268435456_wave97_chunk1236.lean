-- Prove2me | Theorems.hex_f8.hex_a6.Thm_syracuse_descent_seven_mod32_mod268435456_wave97_chunk1236
-- name    : syracuse_descent_seven_mod32_mod268435456_wave97_chunk1236
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:33:31.488574+00:00
-- url     : https://prove2.me/theorems/f8a64208-8153-5148-b687-9328d0ce8f91
-- title:
--   Syracuse 15-step descent, wave 97 chunk 1236 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 97 chunk 1236 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_2c.hex_df.Def_syracuseSevenMod32New32Step18Wave97Chunk1236Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave97_chunk1236 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave97Chunk1236Classes) :
    syracuseStep^[19] n < n := by sorry
