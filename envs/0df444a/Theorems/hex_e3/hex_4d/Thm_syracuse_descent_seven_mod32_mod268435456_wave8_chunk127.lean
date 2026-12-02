-- Prove2me | Theorems.hex_e3.hex_4d.Thm_syracuse_descent_seven_mod32_mod268435456_wave8_chunk127
-- name    : syracuse_descent_seven_mod32_mod268435456_wave8_chunk127
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:58:12.203151+00:00
-- url     : https://prove2.me/theorems/e34dff9f-bb62-536b-beb7-3c18b73c1a8d
-- title:
--   Syracuse 15-step descent, wave 8 chunk 127 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 8 chunk 127 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_48.hex_33.Def_syracuseSevenMod32New28Step14Wave8Chunk127Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave8_chunk127 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave8Chunk127Classes) :
    syracuseStep^[15] n < n := by sorry
