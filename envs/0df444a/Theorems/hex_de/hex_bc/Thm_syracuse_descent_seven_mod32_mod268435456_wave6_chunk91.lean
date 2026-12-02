-- Prove2me | Theorems.hex_de.hex_bc.Thm_syracuse_descent_seven_mod32_mod268435456_wave6_chunk91
-- name    : syracuse_descent_seven_mod32_mod268435456_wave6_chunk91
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:33:16.836335+00:00
-- url     : https://prove2.me/theorems/debcd58c-11ac-5d6c-95e6-c06d77d11b2e
-- title:
--   Syracuse 15-step descent, wave 6 chunk 91 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 6 chunk 91 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d9.hex_39.Def_syracuseSevenMod32New28Step14Wave6Chunk91Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave6_chunk91 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave6Chunk91Classes) :
    syracuseStep^[15] n < n := by sorry
