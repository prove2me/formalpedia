-- Prove2me | Theorems.hex_fb.hex_89.Thm_syracuse_descent_seven_mod32_mod268435456_wave87_chunk1024
-- name    : syracuse_descent_seven_mod32_mod268435456_wave87_chunk1024
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:43:00.659514+00:00
-- url     : https://prove2.me/theorems/fb893f62-0d29-5d45-b9c8-3fd46756d371
-- title:
--   Syracuse 15-step descent, wave 87 chunk 1024 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 87 chunk 1024 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_88.hex_f7.Def_syracuseSevenMod32New32Step18Wave87Chunk1024Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave87_chunk1024 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave87Chunk1024Classes) :
    syracuseStep^[19] n < n := by sorry
