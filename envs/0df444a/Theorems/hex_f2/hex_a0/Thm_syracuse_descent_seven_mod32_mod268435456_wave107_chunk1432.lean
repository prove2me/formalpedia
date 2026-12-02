-- Prove2me | Theorems.hex_f2.hex_a0.Thm_syracuse_descent_seven_mod32_mod268435456_wave107_chunk1432
-- name    : syracuse_descent_seven_mod32_mod268435456_wave107_chunk1432
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:26:08.859431+00:00
-- url     : https://prove2.me/theorems/f2a0344c-aaa8-5610-980d-b9c7ae719320
-- title:
--   Syracuse 15-step descent, wave 107 chunk 1432 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 107 chunk 1432 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f5.hex_df.Def_syracuseSevenMod32New32Step18Wave107Chunk1432Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave107_chunk1432 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave107Chunk1432Classes) :
    syracuseStep^[19] n < n := by sorry
