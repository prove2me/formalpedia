-- Prove2me | Theorems.hex_e4.hex_1d.Thm_syracuse_descent_seven_mod32_mod268435456_wave34_chunk281
-- name    : syracuse_descent_seven_mod32_mod268435456_wave34_chunk281
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:11:01.326761+00:00
-- url     : https://prove2.me/theorems/e41d8e99-f40f-5912-b8ee-4b946c136940
-- title:
--   Syracuse 15-step descent, wave 34 chunk 281 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 34 chunk 281 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f9.hex_e9.Def_syracuseSevenMod32New30Step14Wave34Chunk281Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave34_chunk281 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave34Chunk281Classes) :
    syracuseStep^[15] n < n := by sorry
