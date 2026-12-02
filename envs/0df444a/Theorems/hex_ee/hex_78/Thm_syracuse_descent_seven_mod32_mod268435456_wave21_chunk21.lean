-- Prove2me | Theorems.hex_ee.hex_78.Thm_syracuse_descent_seven_mod32_mod268435456_wave21_chunk21
-- name    : syracuse_descent_seven_mod32_mod268435456_wave21_chunk21
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:55:57.111777+00:00
-- url     : https://prove2.me/theorems/ee78d3d6-7290-5b19-b1b0-c94543367f92
-- title:
--   Syracuse 15-step descent, wave 21 chunk 21 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 21 chunk 21 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e3.hex_69.Def_syracuseSevenMod32New30Step14Wave21Chunk21Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave21_chunk21 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave21Chunk21Classes) :
    syracuseStep^[15] n < n := by sorry
