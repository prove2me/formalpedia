-- Prove2me | Theorems.hex_e7.hex_74.Thm_syracuse_descent_seven_mod32_mod268435456_wave24_chunk82
-- name    : syracuse_descent_seven_mod32_mod268435456_wave24_chunk82
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:26:34.435154+00:00
-- url     : https://prove2.me/theorems/e77456af-05c2-53d4-b2ab-eb0dafafa86a
-- title:
--   Syracuse 15-step descent, wave 24 chunk 82 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 24 chunk 82 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3a.hex_75.Def_syracuseSevenMod32New30Step14Wave24Chunk82Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave24_chunk82 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave24Chunk82Classes) :
    syracuseStep^[15] n < n := by sorry
