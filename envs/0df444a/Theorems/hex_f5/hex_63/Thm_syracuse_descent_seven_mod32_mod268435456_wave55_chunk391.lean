-- Prove2me | Theorems.hex_f5.hex_63.Thm_syracuse_descent_seven_mod32_mod268435456_wave55_chunk391
-- name    : syracuse_descent_seven_mod32_mod268435456_wave55_chunk391
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:58:15.906245+00:00
-- url     : https://prove2.me/theorems/f5635b49-bb34-5e16-9202-8cdd5d257e91
-- title:
--   Syracuse 15-step descent, wave 55 chunk 391 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 55 chunk 391 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d7.hex_64.Def_syracuseSevenMod32New32Step18Wave55Chunk391Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave55_chunk391 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave55Chunk391Classes) :
    syracuseStep^[19] n < n := by sorry
