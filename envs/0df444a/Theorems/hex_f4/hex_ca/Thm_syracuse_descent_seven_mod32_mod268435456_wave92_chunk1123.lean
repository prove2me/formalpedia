-- Prove2me | Theorems.hex_f4.hex_ca.Thm_syracuse_descent_seven_mod32_mod268435456_wave92_chunk1123
-- name    : syracuse_descent_seven_mod32_mod268435456_wave92_chunk1123
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:38:29.09022+00:00
-- url     : https://prove2.me/theorems/f4cad025-94fd-5e3b-bcce-f1d0f92288af
-- title:
--   Syracuse 15-step descent, wave 92 chunk 1123 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 92 chunk 1123 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_eb.hex_94.Def_syracuseSevenMod32New32Step18Wave92Chunk1123Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave92_chunk1123 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave92Chunk1123Classes) :
    syracuseStep^[19] n < n := by sorry
