-- Prove2me | Theorems.hex_f9.hex_7e.Thm_syracuse_descent_seven_mod32_mod268435456_wave8_chunk132
-- name    : syracuse_descent_seven_mod32_mod268435456_wave8_chunk132
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:58:11.469392+00:00
-- url     : https://prove2.me/theorems/f97e7609-c6e3-5f1f-8309-ed57057fc6af
-- title:
--   Syracuse 15-step descent, wave 8 chunk 132 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 8 chunk 132 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_52.hex_90.Def_syracuseSevenMod32New28Step14Wave8Chunk132Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave8_chunk132 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave8Chunk132Classes) :
    syracuseStep^[15] n < n := by sorry
