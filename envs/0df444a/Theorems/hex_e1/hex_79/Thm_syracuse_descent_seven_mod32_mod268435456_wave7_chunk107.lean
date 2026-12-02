-- Prove2me | Theorems.hex_e1.hex_79.Thm_syracuse_descent_seven_mod32_mod268435456_wave7_chunk107
-- name    : syracuse_descent_seven_mod32_mod268435456_wave7_chunk107
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:46:36.859359+00:00
-- url     : https://prove2.me/theorems/e179dc19-e1de-5302-bd46-946026a85775
-- title:
--   Syracuse 15-step descent, wave 7 chunk 107 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 7 chunk 107 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_7b.hex_85.Def_syracuseSevenMod32New28Step14Wave7Chunk107Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave7_chunk107 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave7Chunk107Classes) :
    syracuseStep^[15] n < n := by sorry
