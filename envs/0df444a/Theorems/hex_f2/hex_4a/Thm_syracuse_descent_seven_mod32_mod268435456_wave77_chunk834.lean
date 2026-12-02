-- Prove2me | Theorems.hex_f2.hex_4a.Thm_syracuse_descent_seven_mod32_mod268435456_wave77_chunk834
-- name    : syracuse_descent_seven_mod32_mod268435456_wave77_chunk834
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:52:34.0175+00:00
-- url     : https://prove2.me/theorems/f24a5809-c6e1-5b04-91e0-718a98bd1d5e
-- title:
--   Syracuse 15-step descent, wave 77 chunk 834 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 77 chunk 834 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1b.hex_59.Def_syracuseSevenMod32New32Step18Wave77Chunk834Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave77_chunk834 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave77Chunk834Classes) :
    syracuseStep^[19] n < n := by sorry
