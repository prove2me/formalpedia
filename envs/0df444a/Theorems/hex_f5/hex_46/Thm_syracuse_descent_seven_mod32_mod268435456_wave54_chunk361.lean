-- Prove2me | Theorems.hex_f5.hex_46.Thm_syracuse_descent_seven_mod32_mod268435456_wave54_chunk361
-- name    : syracuse_descent_seven_mod32_mod268435456_wave54_chunk361
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:47:47.587187+00:00
-- url     : https://prove2.me/theorems/f54642f6-1c7d-58b2-9ee9-a92f03ce559d
-- title:
--   Syracuse 15-step descent, wave 54 chunk 361 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 54 chunk 361 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_77.hex_b7.Def_syracuseSevenMod32New32Step18Wave54Chunk361Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave54_chunk361 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave54Chunk361Classes) :
    syracuseStep^[19] n < n := by sorry
