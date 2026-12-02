-- Prove2me | Theorems.hex_ed.hex_3e.Thm_syracuse_descent_seven_mod32_mod268435456_wave7_chunk110
-- name    : syracuse_descent_seven_mod32_mod268435456_wave7_chunk110
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:46:37.183393+00:00
-- url     : https://prove2.me/theorems/ed3e678b-9276-5b60-860b-ec81441d8ede
-- title:
--   Syracuse 15-step descent, wave 7 chunk 110 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 7 chunk 110 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_01.hex_dd.Def_syracuseSevenMod32New28Step14Wave7Chunk110Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave7_chunk110 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave7Chunk110Classes) :
    syracuseStep^[15] n < n := by sorry
