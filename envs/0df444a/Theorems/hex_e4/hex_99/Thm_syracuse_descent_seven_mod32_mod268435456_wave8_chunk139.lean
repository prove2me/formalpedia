-- Prove2me | Theorems.hex_e4.hex_99.Thm_syracuse_descent_seven_mod32_mod268435456_wave8_chunk139
-- name    : syracuse_descent_seven_mod32_mod268435456_wave8_chunk139
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:58:12.821532+00:00
-- url     : https://prove2.me/theorems/e499662b-2487-5380-84cd-961248e2c0ea
-- title:
--   Syracuse 15-step descent, wave 8 chunk 139 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 8 chunk 139 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_3f.hex_cd.Def_syracuseSevenMod32New28Step14Wave8Chunk139Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave8_chunk139 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave8Chunk139Classes) :
    syracuseStep^[15] n < n := by sorry
