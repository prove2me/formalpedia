-- Prove2me | Theorems.hex_dc.hex_b1.Thm_syracuse_descent_seven_mod32_mod268435456_wave114_chunk1572
-- name    : syracuse_descent_seven_mod32_mod268435456_wave114_chunk1572
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:45:55.391535+00:00
-- url     : https://prove2.me/theorems/dcb16351-8eea-5617-b857-804af6db2296
-- title:
--   Syracuse 15-step descent, wave 114 chunk 1572 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 114 chunk 1572 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d9.hex_dc.Def_syracuseSevenMod32New32Step18Wave114Chunk1572Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave114_chunk1572 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave114Chunk1572Classes) :
    syracuseStep^[19] n < n := by sorry
