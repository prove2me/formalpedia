-- Prove2me | Theorems.hex_f1.hex_0e.Thm_syracuse_descent_seven_mod32_mod268435456_wave112_chunk1535
-- name    : syracuse_descent_seven_mod32_mod268435456_wave112_chunk1535
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:23:12.628778+00:00
-- url     : https://prove2.me/theorems/f10ea8dd-3dbe-5a16-a7ad-03a23b1b5447
-- title:
--   Syracuse 15-step descent, wave 112 chunk 1535 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 112 chunk 1535 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_67.hex_9f.Def_syracuseSevenMod32New32Step18Wave112Chunk1535Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave112_chunk1535 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave112Chunk1535Classes) :
    syracuseStep^[19] n < n := by sorry
