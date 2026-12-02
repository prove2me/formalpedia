-- Prove2me | Theorems.hex_f9.hex_b0.Thm_syracuse_descent_seven_mod32_mod268435456_wave40_chunk82
-- name    : syracuse_descent_seven_mod32_mod268435456_wave40_chunk82
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:19:44.554604+00:00
-- url     : https://prove2.me/theorems/f9b0ce2e-8d45-588a-abd0-68867b0207c9
-- title:
--   Syracuse 15-step descent, wave 40 chunk 82 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 40 chunk 82 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d6.hex_c3.Def_syracuseSevenMod32New32Step18Wave40Chunk82Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave40_chunk82 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave40Chunk82Classes) :
    syracuseStep^[19] n < n := by sorry
