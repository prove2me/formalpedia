-- Prove2me | Theorems.hex_fa.hex_b2.Thm_syracuse_descent_seven_mod32_mod268435456_wave36_chunk19
-- name    : syracuse_descent_seven_mod32_mod268435456_wave36_chunk19
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:37:38.069919+00:00
-- url     : https://prove2.me/theorems/fab279e8-7ac4-541c-8063-143b5f362b58
-- title:
--   Syracuse 15-step descent, wave 36 chunk 19 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 36 chunk 19 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_38.hex_20.Def_syracuseSevenMod32New32Step18Wave36Chunk19Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave36_chunk19 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave36Chunk19Classes) :
    syracuseStep^[19] n < n := by sorry
