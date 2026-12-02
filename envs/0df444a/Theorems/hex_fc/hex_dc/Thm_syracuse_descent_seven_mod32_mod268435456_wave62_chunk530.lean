-- Prove2me | Theorems.hex_fc.hex_dc.Thm_syracuse_descent_seven_mod32_mod268435456_wave62_chunk530
-- name    : syracuse_descent_seven_mod32_mod268435456_wave62_chunk530
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:12:41.77115+00:00
-- url     : https://prove2.me/theorems/fcdcf3b4-efe7-578c-a18d-a500a3c7f9d2
-- title:
--   Syracuse 15-step descent, wave 62 chunk 530 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 62 chunk 530 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_aa.hex_8a.Def_syracuseSevenMod32New32Step18Wave62Chunk530Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave62_chunk530 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave62Chunk530Classes) :
    syracuseStep^[19] n < n := by sorry
