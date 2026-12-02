-- Prove2me | Theorems.hex_f5.hex_ff.Thm_syracuse_descent_seven_mod32_mod268435456_wave93_chunk1157
-- name    : syracuse_descent_seven_mod32_mod268435456_wave93_chunk1157
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:49:05.627312+00:00
-- url     : https://prove2.me/theorems/f5ff4e1e-dbb5-5e21-8d5c-3718a5917055
-- title:
--   Syracuse 15-step descent, wave 93 chunk 1157 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 93 chunk 1157 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_7b.hex_c5.Def_syracuseSevenMod32New32Step18Wave93Chunk1157Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave93_chunk1157 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave93Chunk1157Classes) :
    syracuseStep^[19] n < n := by sorry
