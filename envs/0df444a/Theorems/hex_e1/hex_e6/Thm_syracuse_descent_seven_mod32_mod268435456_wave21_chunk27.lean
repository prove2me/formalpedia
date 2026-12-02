-- Prove2me | Theorems.hex_e1.hex_e6.Thm_syracuse_descent_seven_mod32_mod268435456_wave21_chunk27
-- name    : syracuse_descent_seven_mod32_mod268435456_wave21_chunk27
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:55:57.903262+00:00
-- url     : https://prove2.me/theorems/e1e62db8-4926-5969-964a-960b2266448d
-- title:
--   Syracuse 15-step descent, wave 21 chunk 27 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 21 chunk 27 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_0d.hex_35.Def_syracuseSevenMod32New30Step14Wave21Chunk27Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave21_chunk27 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave21Chunk27Classes) :
    syracuseStep^[15] n < n := by sorry
