-- Prove2me | Theorems.hex_e6.hex_cd.Thm_syracuse_descent_seven_mod32_mod268435456_wave8_chunk123
-- name    : syracuse_descent_seven_mod32_mod268435456_wave8_chunk123
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:58:11.540119+00:00
-- url     : https://prove2.me/theorems/e6cd092b-2aa7-5e95-80f3-423a06054d36
-- title:
--   Syracuse 15-step descent, wave 8 chunk 123 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 8 chunk 123 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_61.hex_05.Def_syracuseSevenMod32New28Step14Wave8Chunk123Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave8_chunk123 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave8Chunk123Classes) :
    syracuseStep^[15] n < n := by sorry
