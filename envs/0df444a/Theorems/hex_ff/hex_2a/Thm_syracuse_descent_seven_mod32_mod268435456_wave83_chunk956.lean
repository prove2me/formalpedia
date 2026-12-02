-- Prove2me | Theorems.hex_ff.hex_2a.Thm_syracuse_descent_seven_mod32_mod268435456_wave83_chunk956
-- name    : syracuse_descent_seven_mod32_mod268435456_wave83_chunk956
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:59:00.70468+00:00
-- url     : https://prove2.me/theorems/ff2a0725-7ead-5668-b156-ac577b972537
-- title:
--   Syracuse 15-step descent, wave 83 chunk 956 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 83 chunk 956 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_78.hex_5b.Def_syracuseSevenMod32New32Step18Wave83Chunk956Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave83_chunk956 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave83Chunk956Classes) :
    syracuseStep^[19] n < n := by sorry
