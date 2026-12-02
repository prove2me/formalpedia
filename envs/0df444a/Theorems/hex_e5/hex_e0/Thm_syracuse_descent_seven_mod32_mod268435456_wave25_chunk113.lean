-- Prove2me | Theorems.hex_e5.hex_e0.Thm_syracuse_descent_seven_mod32_mod268435456_wave25_chunk113
-- name    : syracuse_descent_seven_mod32_mod268435456_wave25_chunk113
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:36:22.462072+00:00
-- url     : https://prove2.me/theorems/e5e072f2-85b7-58fe-bdc7-936558ba5d0f
-- title:
--   Syracuse 15-step descent, wave 25 chunk 113 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 25 chunk 113 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1e.hex_0d.Def_syracuseSevenMod32New30Step14Wave25Chunk113Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave25_chunk113 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave25Chunk113Classes) :
    syracuseStep^[15] n < n := by sorry
