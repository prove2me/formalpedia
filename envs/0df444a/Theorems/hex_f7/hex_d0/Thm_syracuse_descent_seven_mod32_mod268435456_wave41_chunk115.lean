-- Prove2me | Theorems.hex_f7.hex_d0.Thm_syracuse_descent_seven_mod32_mod268435456_wave41_chunk115
-- name    : syracuse_descent_seven_mod32_mod268435456_wave41_chunk115
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:30:03.480553+00:00
-- url     : https://prove2.me/theorems/f7d03e41-2dc0-52e2-b801-f7999f4f79fd
-- title:
--   Syracuse 15-step descent, wave 41 chunk 115 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 41 chunk 115 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ba.hex_f5.Def_syracuseSevenMod32New32Step18Wave41Chunk115Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave41_chunk115 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave41Chunk115Classes) :
    syracuseStep^[19] n < n := by sorry
