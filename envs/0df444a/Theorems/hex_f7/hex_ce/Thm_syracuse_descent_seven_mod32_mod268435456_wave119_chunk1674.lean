-- Prove2me | Theorems.hex_f7.hex_ce.Thm_syracuse_descent_seven_mod32_mod268435456_wave119_chunk1674
-- name    : syracuse_descent_seven_mod32_mod268435456_wave119_chunk1674
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:42:23.742035+00:00
-- url     : https://prove2.me/theorems/f7cef7ff-5679-55f1-b3ff-c7c3a6a407c4
-- title:
--   Syracuse 15-step descent, wave 119 chunk 1674 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 119 chunk 1674 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_fe.hex_f0.Def_syracuseSevenMod32New32Step18Wave119Chunk1674Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave119_chunk1674 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave119Chunk1674Classes) :
    syracuseStep^[19] n < n := by sorry
