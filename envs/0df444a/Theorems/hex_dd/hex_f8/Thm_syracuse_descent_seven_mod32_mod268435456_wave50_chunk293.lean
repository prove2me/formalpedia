-- Prove2me | Theorems.hex_dd.hex_f8.Thm_syracuse_descent_seven_mod32_mod268435456_wave50_chunk293
-- name    : syracuse_descent_seven_mod32_mod268435456_wave50_chunk293
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:03:51.407185+00:00
-- url     : https://prove2.me/theorems/ddf87aee-0e9c-5f73-b7cf-2afa1812c2a5
-- title:
--   Syracuse 15-step descent, wave 50 chunk 293 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 50 chunk 293 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c1.hex_42.Def_syracuseSevenMod32New32Step18Wave50Chunk293Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave50_chunk293 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave50Chunk293Classes) :
    syracuseStep^[19] n < n := by sorry
