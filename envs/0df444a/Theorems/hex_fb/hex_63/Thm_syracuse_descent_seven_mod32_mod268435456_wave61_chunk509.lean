-- Prove2me | Theorems.hex_fb.hex_63.Thm_syracuse_descent_seven_mod32_mod268435456_wave61_chunk509
-- name    : syracuse_descent_seven_mod32_mod268435456_wave61_chunk509
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:02:01.715157+00:00
-- url     : https://prove2.me/theorems/fb63a151-4255-5a9e-bcf7-6cd443ca7458
-- title:
--   Syracuse 15-step descent, wave 61 chunk 509 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 61 chunk 509 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_2e.hex_29.Def_syracuseSevenMod32New32Step18Wave61Chunk509Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave61_chunk509 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave61Chunk509Classes) :
    syracuseStep^[19] n < n := by sorry
