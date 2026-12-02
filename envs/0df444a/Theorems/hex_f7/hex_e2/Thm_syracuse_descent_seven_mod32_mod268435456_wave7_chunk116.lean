-- Prove2me | Theorems.hex_f7.hex_e2.Thm_syracuse_descent_seven_mod32_mod268435456_wave7_chunk116
-- name    : syracuse_descent_seven_mod32_mod268435456_wave7_chunk116
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:46:38.680925+00:00
-- url     : https://prove2.me/theorems/f7e21a54-e6a4-56b3-9e3d-957ccecf8d32
-- title:
--   Syracuse 15-step descent, wave 7 chunk 116 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 7 chunk 116 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_8a.hex_04.Def_syracuseSevenMod32New28Step14Wave7Chunk116Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave7_chunk116 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave7Chunk116Classes) :
    syracuseStep^[15] n < n := by sorry
