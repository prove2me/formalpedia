-- Prove2me | Theorems.hex_ee.hex_61.Thm_syracuse_descent_seven_mod32_mod268435456_wave118_chunk1644
-- name    : syracuse_descent_seven_mod32_mod268435456_wave118_chunk1644
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:31:06.181648+00:00
-- url     : https://prove2.me/theorems/ee61d14d-5aa9-5705-b8bd-61ef6bd4dd69
-- title:
--   Syracuse 15-step descent, wave 118 chunk 1644 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 118 chunk 1644 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_95.hex_8b.Def_syracuseSevenMod32New32Step18Wave118Chunk1644Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave118_chunk1644 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave118Chunk1644Classes) :
    syracuseStep^[19] n < n := by sorry
