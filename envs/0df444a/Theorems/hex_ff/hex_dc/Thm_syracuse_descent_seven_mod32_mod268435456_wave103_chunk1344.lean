-- Prove2me | Theorems.hex_ff.hex_dc.Thm_syracuse_descent_seven_mod32_mod268435456_wave103_chunk1344
-- name    : syracuse_descent_seven_mod32_mod268435456_wave103_chunk1344
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:40:49.10126+00:00
-- url     : https://prove2.me/theorems/ffdc6511-96ce-527b-9137-f900e83e9182
-- title:
--   Syracuse 15-step descent, wave 103 chunk 1344 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 103 chunk 1344 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f5.hex_dc.Def_syracuseSevenMod32New32Step18Wave103Chunk1344Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave103_chunk1344 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave103Chunk1344Classes) :
    syracuseStep^[19] n < n := by sorry
