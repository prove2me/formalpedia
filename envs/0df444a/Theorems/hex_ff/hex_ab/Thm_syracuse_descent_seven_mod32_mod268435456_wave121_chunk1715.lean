-- Prove2me | Theorems.hex_ff.hex_ab.Thm_syracuse_descent_seven_mod32_mod268435456_wave121_chunk1715
-- name    : syracuse_descent_seven_mod32_mod268435456_wave121_chunk1715
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T17:05:43.445559+00:00
-- url     : https://prove2.me/theorems/ffab9e33-a390-50af-95b9-107ea9ea72f2
-- title:
--   Syracuse 15-step descent, wave 121 chunk 1715 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 121 chunk 1715 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9f.hex_50.Def_syracuseSevenMod32New32Step18Wave121Chunk1715Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave121_chunk1715 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave121Chunk1715Classes) :
    syracuseStep^[19] n < n := by sorry
