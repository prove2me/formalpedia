-- Prove2me | Theorems.hex_f2.hex_53.Thm_syracuse_descent_seven_mod32_mod268435456_wave23_chunk62
-- name    : syracuse_descent_seven_mod32_mod268435456_wave23_chunk62
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:16:45.325337+00:00
-- url     : https://prove2.me/theorems/f253aed4-e4ef-521a-9ed5-e35fa7deda40
-- title:
--   Syracuse 15-step descent, wave 23 chunk 62 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 23 chunk 62 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_36.hex_96.Def_syracuseSevenMod32New30Step14Wave23Chunk62Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave23_chunk62 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave23Chunk62Classes) :
    syracuseStep^[15] n < n := by sorry
