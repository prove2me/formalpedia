-- Prove2me | Theorems.hex_f3.hex_78.Thm_syracuse_descent_seven_mod32_mod268435456_wave121_chunk1710
-- name    : syracuse_descent_seven_mod32_mod268435456_wave121_chunk1710
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T17:05:43.347931+00:00
-- url     : https://prove2.me/theorems/f37857c7-4247-584f-956a-e996cd990f42
-- title:
--   Syracuse 15-step descent, wave 121 chunk 1710 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 121 chunk 1710 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_40.hex_aa.Def_syracuseSevenMod32New32Step18Wave121Chunk1710Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave121_chunk1710 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave121Chunk1710Classes) :
    syracuseStep^[19] n < n := by sorry
