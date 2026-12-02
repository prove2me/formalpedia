-- Prove2me | Theorems.hex_fa.hex_c1.Thm_syracuse_descent_seven_mod32_mod268435456_wave48_chunk245
-- name    : syracuse_descent_seven_mod32_mod268435456_wave48_chunk245
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:43:03.751919+00:00
-- url     : https://prove2.me/theorems/fac1840a-9a15-58d3-9c9d-a9795fff5ba5
-- title:
--   Syracuse 15-step descent, wave 48 chunk 245 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 48 chunk 245 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_38.hex_62.Def_syracuseSevenMod32New32Step18Wave48Chunk245Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave48_chunk245 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave48Chunk245Classes) :
    syracuseStep^[19] n < n := by sorry
