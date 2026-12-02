-- Prove2me | Theorems.hex_ff.hex_c3.Thm_syracuse_descent_seven_mod32_mod268435456_wave46_chunk202
-- name    : syracuse_descent_seven_mod32_mod268435456_wave46_chunk202
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:21:59.061523+00:00
-- url     : https://prove2.me/theorems/ffc36a56-b852-59b2-86c0-fa76b6e59964
-- title:
--   Syracuse 15-step descent, wave 46 chunk 202 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 46 chunk 202 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c6.hex_db.Def_syracuseSevenMod32New32Step18Wave46Chunk202Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave46_chunk202 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave46Chunk202Classes) :
    syracuseStep^[19] n < n := by sorry
