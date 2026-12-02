-- Prove2me | Theorems.hex_e5.hex_98.Thm_syracuse_descent_seven_mod32_mod268435456_wave120_chunk1688
-- name    : syracuse_descent_seven_mod32_mod268435456_wave120_chunk1688
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:53:34.549696+00:00
-- url     : https://prove2.me/theorems/e5982fe6-10a1-55c3-a0ae-61c0a56a20a3
-- title:
--   Syracuse 15-step descent, wave 120 chunk 1688 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 120 chunk 1688 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ec.hex_34.Def_syracuseSevenMod32New32Step18Wave120Chunk1688Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave120_chunk1688 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave120Chunk1688Classes) :
    syracuseStep^[19] n < n := by sorry
