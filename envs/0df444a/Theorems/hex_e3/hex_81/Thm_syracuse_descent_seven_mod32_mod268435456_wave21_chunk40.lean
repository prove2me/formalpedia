-- Prove2me | Theorems.hex_e3.hex_81.Thm_syracuse_descent_seven_mod32_mod268435456_wave21_chunk40
-- name    : syracuse_descent_seven_mod32_mod268435456_wave21_chunk40
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:55:58.394474+00:00
-- url     : https://prove2.me/theorems/e3813506-f023-578d-a461-35ea8a4b6ed4
-- title:
--   Syracuse 15-step descent, wave 21 chunk 40 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 21 chunk 40 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_8e.hex_69.Def_syracuseSevenMod32New30Step14Wave21Chunk40Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave21_chunk40 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave21Chunk40Classes) :
    syracuseStep^[15] n < n := by sorry
