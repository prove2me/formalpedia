-- Prove2me | Theorems.hex_e5.hex_fb.Thm_syracuse_descent_seven_mod32_mod268435456_wave32_chunk254
-- name    : syracuse_descent_seven_mod32_mod268435456_wave32_chunk254
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:48:55.926638+00:00
-- url     : https://prove2.me/theorems/e5fb1a23-5e6d-54a8-8993-06520d0eb248
-- title:
--   Syracuse 15-step descent, wave 32 chunk 254 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 32 chunk 254 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_0d.hex_06.Def_syracuseSevenMod32New30Step14Wave32Chunk254Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave32_chunk254 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave32Chunk254Classes) :
    syracuseStep^[15] n < n := by sorry
