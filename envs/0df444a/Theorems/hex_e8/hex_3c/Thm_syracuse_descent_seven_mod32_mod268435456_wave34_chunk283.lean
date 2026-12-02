-- Prove2me | Theorems.hex_e8.hex_3c.Thm_syracuse_descent_seven_mod32_mod268435456_wave34_chunk283
-- name    : syracuse_descent_seven_mod32_mod268435456_wave34_chunk283
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:11:02.158506+00:00
-- url     : https://prove2.me/theorems/e83cf1f4-2b6e-56ad-a718-5bf6ef0fb1cc
-- title:
--   Syracuse 15-step descent, wave 34 chunk 283 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 34 chunk 283 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_99.hex_51.Def_syracuseSevenMod32New30Step14Wave34Chunk283Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave34_chunk283 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave34Chunk283Classes) :
    syracuseStep^[15] n < n := by sorry
