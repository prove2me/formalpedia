-- Prove2me | Theorems.hex_f7.hex_d1.Thm_syracuse_descent_seven_mod32_mod268435456_wave28_chunk168
-- name    : syracuse_descent_seven_mod32_mod268435456_wave28_chunk168
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:06:39.316085+00:00
-- url     : https://prove2.me/theorems/f7d1bf41-dfd6-5579-b47c-b5905ca83d96
-- title:
--   Syracuse 15-step descent, wave 28 chunk 168 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 28 chunk 168 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_6e.hex_2b.Def_syracuseSevenMod32New30Step14Wave28Chunk168Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave28_chunk168 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave28Chunk168Classes) :
    syracuseStep^[15] n < n := by sorry
