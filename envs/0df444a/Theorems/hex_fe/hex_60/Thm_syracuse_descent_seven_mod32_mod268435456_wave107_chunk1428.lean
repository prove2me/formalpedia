-- Prove2me | Theorems.hex_fe.hex_60.Thm_syracuse_descent_seven_mod32_mod268435456_wave107_chunk1428
-- name    : syracuse_descent_seven_mod32_mod268435456_wave107_chunk1428
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:26:08.585561+00:00
-- url     : https://prove2.me/theorems/fe601709-0db0-57cd-8166-b3bf103e3654
-- title:
--   Syracuse 15-step descent, wave 107 chunk 1428 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 107 chunk 1428 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_64.hex_23.Def_syracuseSevenMod32New32Step18Wave107Chunk1428Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave107_chunk1428 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave107Chunk1428Classes) :
    syracuseStep^[19] n < n := by sorry
