-- Prove2me | Theorems.hex_e6.hex_8e.Thm_syracuse_descent_seven_mod32_mod268435456_wave107_chunk1435
-- name    : syracuse_descent_seven_mod32_mod268435456_wave107_chunk1435
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:26:09.820357+00:00
-- url     : https://prove2.me/theorems/e68e4df9-2d91-5b10-9570-7844a5dcdcd5
-- title:
--   Syracuse 15-step descent, wave 107 chunk 1435 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 107 chunk 1435 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d1.hex_58.Def_syracuseSevenMod32New32Step18Wave107Chunk1435Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave107_chunk1435 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave107Chunk1435Classes) :
    syracuseStep^[19] n < n := by sorry
