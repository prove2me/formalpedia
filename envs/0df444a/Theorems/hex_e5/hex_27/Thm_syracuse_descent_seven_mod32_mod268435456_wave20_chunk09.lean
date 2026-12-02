-- Prove2me | Theorems.hex_e5.hex_27.Thm_syracuse_descent_seven_mod32_mod268435456_wave20_chunk09
-- name    : syracuse_descent_seven_mod32_mod268435456_wave20_chunk09
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:44:50.170259+00:00
-- url     : https://prove2.me/theorems/e52796af-bd83-513e-83ef-eb0b0098aa16
-- title:
--   Syracuse 15-step descent, wave 20 chunk 9 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 20 chunk 9 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e7.hex_c8.Def_syracuseSevenMod32New30Step14Wave20Chunk09Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave20_chunk09 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave20Chunk09Classes) :
    syracuseStep^[15] n < n := by sorry
