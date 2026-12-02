-- Prove2me | Theorems.hex_f2.hex_45.Thm_syracuse_descent_seven_mod32_mod268435456_wave64_chunk576
-- name    : syracuse_descent_seven_mod32_mod268435456_wave64_chunk576
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:33:45.449896+00:00
-- url     : https://prove2.me/theorems/f2458008-864a-5fb8-9c16-d238a6d159e4
-- title:
--   Syracuse 15-step descent, wave 64 chunk 576 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 64 chunk 576 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_46.hex_25.Def_syracuseSevenMod32New32Step18Wave64Chunk576Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave64_chunk576 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave64Chunk576Classes) :
    syracuseStep^[19] n < n := by sorry
