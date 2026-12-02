-- Prove2me | Theorems.hex_ea.hex_f4.Thm_syracuse_descent_seven_mod32_mod268435456_wave26_chunk133
-- name    : syracuse_descent_seven_mod32_mod268435456_wave26_chunk133
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:46:36.43409+00:00
-- url     : https://prove2.me/theorems/eaf45073-3d00-5915-8698-37d6b9f098b6
-- title:
--   Syracuse 15-step descent, wave 26 chunk 133 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 26 chunk 133 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c5.hex_4e.Def_syracuseSevenMod32New30Step14Wave26Chunk133Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave26_chunk133 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave26Chunk133Classes) :
    syracuseStep^[15] n < n := by sorry
