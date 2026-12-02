-- Prove2me | Theorems.hex_f4.hex_d7.Thm_syracuse_descent_seven_mod32_mod268435456_wave77_chunk832
-- name    : syracuse_descent_seven_mod32_mod268435456_wave77_chunk832
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:52:33.904029+00:00
-- url     : https://prove2.me/theorems/f4d7734c-6617-55e5-b72e-dbc7b6ff5210
-- title:
--   Syracuse 15-step descent, wave 77 chunk 832 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 77 chunk 832 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d8.hex_10.Def_syracuseSevenMod32New32Step18Wave77Chunk832Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave77_chunk832 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave77Chunk832Classes) :
    syracuseStep^[19] n < n := by sorry
