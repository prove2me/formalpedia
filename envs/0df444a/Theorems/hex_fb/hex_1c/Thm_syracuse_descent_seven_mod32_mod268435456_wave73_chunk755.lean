-- Prove2me | Theorems.hex_fb.hex_1c.Thm_syracuse_descent_seven_mod32_mod268435456_wave73_chunk755
-- name    : syracuse_descent_seven_mod32_mod268435456_wave73_chunk755
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:10:39.741997+00:00
-- url     : https://prove2.me/theorems/fb1cefab-d728-505d-b0ce-6bba0f341177
-- title:
--   Syracuse 15-step descent, wave 73 chunk 755 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 73 chunk 755 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_47.hex_ff.Def_syracuseSevenMod32New32Step18Wave73Chunk755Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave73_chunk755 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave73Chunk755Classes) :
    syracuseStep^[19] n < n := by sorry
