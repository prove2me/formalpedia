-- Prove2me | Theorems.hex_f5.hex_39.Thm_syracuse_descent_seven_mod32_mod268435456_wave39_chunk79
-- name    : syracuse_descent_seven_mod32_mod268435456_wave39_chunk79
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:08:52.092544+00:00
-- url     : https://prove2.me/theorems/f539791d-48b8-59e4-b721-8e1935b06c75
-- title:
--   Syracuse 15-step descent, wave 39 chunk 79 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 39 chunk 79 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c8.hex_13.Def_syracuseSevenMod32New32Step18Wave39Chunk79Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave39_chunk79 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave39Chunk79Classes) :
    syracuseStep^[19] n < n := by sorry
