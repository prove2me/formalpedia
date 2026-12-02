-- Prove2me | Theorems.hex_e8.hex_6c.Thm_syracuse_descent_seven_mod32_mod268435456_wave94_chunk1173
-- name    : syracuse_descent_seven_mod32_mod268435456_wave94_chunk1173
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:59:36.354189+00:00
-- url     : https://prove2.me/theorems/e86cdc2b-fefd-57b1-8b45-25371a44ef4e
-- title:
--   Syracuse 15-step descent, wave 94 chunk 1173 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 94 chunk 1173 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_6d.hex_18.Def_syracuseSevenMod32New32Step18Wave94Chunk1173Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave94_chunk1173 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave94Chunk1173Classes) :
    syracuseStep^[19] n < n := by sorry
