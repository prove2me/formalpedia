-- Prove2me | Theorems.hex_e5.hex_4a.Thm_syracuse_descent_seven_mod32_mod268435456_wave79_chunk878
-- name    : syracuse_descent_seven_mod32_mod268435456_wave79_chunk878
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:14:24.327637+00:00
-- url     : https://prove2.me/theorems/e54a2d60-b1dd-59f4-b6e5-246528121f34
-- title:
--   Syracuse 15-step descent, wave 79 chunk 878 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 79 chunk 878 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_08.hex_e3.Def_syracuseSevenMod32New32Step18Wave79Chunk878Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave79_chunk878 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave79Chunk878Classes) :
    syracuseStep^[19] n < n := by sorry
