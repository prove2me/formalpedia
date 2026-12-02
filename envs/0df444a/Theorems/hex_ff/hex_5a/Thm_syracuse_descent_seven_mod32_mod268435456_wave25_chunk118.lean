-- Prove2me | Theorems.hex_ff.hex_5a.Thm_syracuse_descent_seven_mod32_mod268435456_wave25_chunk118
-- name    : syracuse_descent_seven_mod32_mod268435456_wave25_chunk118
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:36:21.901994+00:00
-- url     : https://prove2.me/theorems/ff5a10d0-e31a-54dd-b51d-a1737a825163
-- title:
--   Syracuse 15-step descent, wave 25 chunk 118 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 25 chunk 118 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_93.hex_b3.Def_syracuseSevenMod32New30Step14Wave25Chunk118Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave25_chunk118 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave25Chunk118Classes) :
    syracuseStep^[15] n < n := by sorry
