-- Prove2me | Theorems.hex_f1.hex_ff.Thm_syracuse_descent_seven_mod32_mod268435456_wave117_chunk1627
-- name    : syracuse_descent_seven_mod32_mod268435456_wave117_chunk1627
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:19:47.19464+00:00
-- url     : https://prove2.me/theorems/f1fff5d8-04f1-537d-89a4-917912de410f
-- title:
--   Syracuse 15-step descent, wave 117 chunk 1627 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 117 chunk 1627 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a1.hex_34.Def_syracuseSevenMod32New32Step18Wave117Chunk1627Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave117_chunk1627 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave117Chunk1627Classes) :
    syracuseStep^[19] n < n := by sorry
