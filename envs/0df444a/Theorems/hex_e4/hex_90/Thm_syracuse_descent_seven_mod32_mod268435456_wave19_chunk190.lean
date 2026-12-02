-- Prove2me | Theorems.hex_e4.hex_90.Thm_syracuse_descent_seven_mod32_mod268435456_wave19_chunk190
-- name    : syracuse_descent_seven_mod32_mod268435456_wave19_chunk190
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:31:50.597076+00:00
-- url     : https://prove2.me/theorems/e490730d-c41f-5718-aaa9-ee3eca72eb5d
-- title:
--   Syracuse 15-step descent, wave 19 chunk 190 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 19 chunk 190 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b8.hex_12.Def_syracuseSevenMod32New28Step16Wave19Chunk190Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave19_chunk190 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave19Chunk190Classes) :
    syracuseStep^[17] n < n := by sorry
