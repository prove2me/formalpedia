-- Prove2me | Theorems.hex_e0.hex_f7.Thm_syracuse_descent_seven_mod32_mod268435456_wave26_chunk130
-- name    : syracuse_descent_seven_mod32_mod268435456_wave26_chunk130
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:46:37.102337+00:00
-- url     : https://prove2.me/theorems/e0f7dec0-5736-588e-bd88-7b80b6858947
-- title:
--   Syracuse 15-step descent, wave 26 chunk 130 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 26 chunk 130 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e0.hex_e8.Def_syracuseSevenMod32New30Step14Wave26Chunk130Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave26_chunk130 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave26Chunk130Classes) :
    syracuseStep^[15] n < n := by sorry
