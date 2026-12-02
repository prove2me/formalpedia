-- Prove2me | Theorems.hex_e1.hex_10.Thm_syracuse_descent_seven_mod32_mod268435456_wave34_chunk291
-- name    : syracuse_descent_seven_mod32_mod268435456_wave34_chunk291
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:11:02.593628+00:00
-- url     : https://prove2.me/theorems/e1105bef-3489-5757-be76-2c78e88b120a
-- title:
--   Syracuse 15-step descent, wave 34 chunk 291 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 34 chunk 291 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f7.hex_a7.Def_syracuseSevenMod32New30Step14Wave34Chunk291Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave34_chunk291 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave34Chunk291Classes) :
    syracuseStep^[15] n < n := by sorry
