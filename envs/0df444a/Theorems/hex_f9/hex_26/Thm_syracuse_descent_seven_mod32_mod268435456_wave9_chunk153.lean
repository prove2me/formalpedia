-- Prove2me | Theorems.hex_f9.hex_26.Thm_syracuse_descent_seven_mod32_mod268435456_wave9_chunk153
-- name    : syracuse_descent_seven_mod32_mod268435456_wave9_chunk153
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:08:43.645153+00:00
-- url     : https://prove2.me/theorems/f926d0ca-936a-5863-8746-30962351c022
-- title:
--   Syracuse 15-step descent, wave 9 chunk 153 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 9 chunk 153 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_8e.hex_d8.Def_syracuseSevenMod32New28Step14Wave9Chunk153Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave9_chunk153 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave9Chunk153Classes) :
    syracuseStep^[15] n < n := by sorry
