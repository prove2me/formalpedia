-- Prove2me | Theorems.hex_dd.hex_85.Thm_syracuse_descent_seven_mod32_mod268435456_wave6_chunk82
-- name    : syracuse_descent_seven_mod32_mod268435456_wave6_chunk82
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:33:16.104019+00:00
-- url     : https://prove2.me/theorems/dd857ac7-60bf-5bca-a0b9-8188b9bb0f8d
-- title:
--   Syracuse 15-step descent, wave 6 chunk 82 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 6 chunk 82 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_4c.hex_0c.Def_syracuseSevenMod32New28Step14Wave6Chunk82Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave6_chunk82 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave6Chunk82Classes) :
    syracuseStep^[15] n < n := by sorry
