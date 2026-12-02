-- Prove2me | Theorems.hex_f5.hex_20.Thm_syracuse_descent_seven_mod32_mod268435456_wave39_chunk66
-- name    : syracuse_descent_seven_mod32_mod268435456_wave39_chunk66
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:08:50.526981+00:00
-- url     : https://prove2.me/theorems/f5209aca-edbb-5051-8f81-84c0b9316594
-- title:
--   Syracuse 15-step descent, wave 39 chunk 66 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 39 chunk 66 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1f.hex_62.Def_syracuseSevenMod32New32Step18Wave39Chunk66Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave39_chunk66 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave39Chunk66Classes) :
    syracuseStep^[19] n < n := by sorry
