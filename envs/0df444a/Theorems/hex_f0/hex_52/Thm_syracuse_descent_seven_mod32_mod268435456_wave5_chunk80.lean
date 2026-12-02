-- Prove2me | Theorems.hex_f0.hex_52.Thm_syracuse_descent_seven_mod32_mod268435456_wave5_chunk80
-- name    : syracuse_descent_seven_mod32_mod268435456_wave5_chunk80
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:22:10.426957+00:00
-- url     : https://prove2.me/theorems/f052a400-24e2-5dec-9e4e-ccc9ecca03ee
-- title:
--   Syracuse 15-step descent, wave 5 chunk 80 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 5 chunk 80 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_8c.hex_3e.Def_syracuseSevenMod32New28Step14Wave5Chunk80Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave5_chunk80 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave5Chunk80Classes) :
    syracuseStep^[15] n < n := by sorry
