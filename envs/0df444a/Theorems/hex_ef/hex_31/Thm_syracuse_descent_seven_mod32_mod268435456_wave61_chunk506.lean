-- Prove2me | Theorems.hex_ef.hex_31.Thm_syracuse_descent_seven_mod32_mod268435456_wave61_chunk506
-- name    : syracuse_descent_seven_mod32_mod268435456_wave61_chunk506
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:02:01.203837+00:00
-- url     : https://prove2.me/theorems/ef3175a1-eba6-5797-a148-0dd3a3a3994d
-- title:
--   Syracuse 15-step descent, wave 61 chunk 506 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 61 chunk 506 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_2c.hex_5b.Def_syracuseSevenMod32New32Step18Wave61Chunk506Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave61_chunk506 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave61Chunk506Classes) :
    syracuseStep^[19] n < n := by sorry
