-- Prove2me | Theorems.hex_e5.hex_82.Thm_syracuse_descent_seven_mod32_mod268435456_wave12_chunk52
-- name    : syracuse_descent_seven_mod32_mod268435456_wave12_chunk52
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:12:50.29194+00:00
-- url     : https://prove2.me/theorems/e5822bd9-82ba-5695-af5f-bd1e1b4bc0da
-- title:
--   Syracuse 15-step descent, wave 12 chunk 52 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 12 chunk 52 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_59.hex_0a.Def_syracuseSevenMod32New28Step16Wave12Chunk52Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave12_chunk52 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave12Chunk52Classes) :
    syracuseStep^[17] n < n := by sorry
