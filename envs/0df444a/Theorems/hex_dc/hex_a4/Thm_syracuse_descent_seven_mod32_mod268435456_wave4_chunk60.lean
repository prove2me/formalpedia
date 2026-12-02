-- Prove2me | Theorems.hex_dc.hex_a4.Thm_syracuse_descent_seven_mod32_mod268435456_wave4_chunk60
-- name    : syracuse_descent_seven_mod32_mod268435456_wave4_chunk60
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:11:17.072439+00:00
-- url     : https://prove2.me/theorems/dca4a324-56a4-5606-a566-d6e37a51a5c3
-- title:
--   Syracuse 15-step descent, wave 4 chunk 60 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 4 chunk 60 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_29.hex_04.Def_syracuseSevenMod32New28Step14Wave4Chunk60Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave4_chunk60 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave4Chunk60Classes) :
    syracuseStep^[15] n < n := by sorry
