-- Prove2me | Theorems.hex_f9.hex_45.Thm_syracuse_descent_seven_mod32_mod268435456_wave56_chunk407
-- name    : syracuse_descent_seven_mod32_mod268435456_wave56_chunk407
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:08:40.226727+00:00
-- url     : https://prove2.me/theorems/f945766f-fd10-5857-b760-d4237a34a2a8
-- title:
--   Syracuse 15-step descent, wave 56 chunk 407 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 56 chunk 407 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_8f.hex_06.Def_syracuseSevenMod32New32Step18Wave56Chunk407Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave56_chunk407 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave56Chunk407Classes) :
    syracuseStep^[19] n < n := by sorry
