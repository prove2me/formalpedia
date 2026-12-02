-- Prove2me | Theorems.hex_fd.hex_67.Thm_syracuse_descent_seven_mod32_mod268435456_wave72_chunk738
-- name    : syracuse_descent_seven_mod32_mod268435456_wave72_chunk738
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:00:06.866151+00:00
-- url     : https://prove2.me/theorems/fd674f7e-68d1-5be1-a6da-80db5c7038f4
-- title:
--   Syracuse 15-step descent, wave 72 chunk 738 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 72 chunk 738 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_8e.hex_9b.Def_syracuseSevenMod32New32Step18Wave72Chunk738Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave72_chunk738 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave72Chunk738Classes) :
    syracuseStep^[19] n < n := by sorry
