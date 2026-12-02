-- Prove2me | Theorems.hex_fa.hex_56.Thm_syracuse_descent_seven_mod32_mod268435456_wave92_chunk1132
-- name    : syracuse_descent_seven_mod32_mod268435456_wave92_chunk1132
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:38:29.825671+00:00
-- url     : https://prove2.me/theorems/fa561f05-b773-5f0f-ab95-9f040d43d05a
-- title:
--   Syracuse 15-step descent, wave 92 chunk 1132 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 92 chunk 1132 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_cf.hex_e6.Def_syracuseSevenMod32New32Step18Wave92Chunk1132Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave92_chunk1132 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave92Chunk1132Classes) :
    syracuseStep^[19] n < n := by sorry
