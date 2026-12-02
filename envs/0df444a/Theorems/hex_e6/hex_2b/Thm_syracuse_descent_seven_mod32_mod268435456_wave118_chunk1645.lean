-- Prove2me | Theorems.hex_e6.hex_2b.Thm_syracuse_descent_seven_mod32_mod268435456_wave118_chunk1645
-- name    : syracuse_descent_seven_mod32_mod268435456_wave118_chunk1645
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:31:06.126286+00:00
-- url     : https://prove2.me/theorems/e62bdba6-1eea-5328-b0d1-ee2dfaf1f42c
-- title:
--   Syracuse 15-step descent, wave 118 chunk 1645 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 118 chunk 1645 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9b.hex_bc.Def_syracuseSevenMod32New32Step18Wave118Chunk1645Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave118_chunk1645 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave118Chunk1645Classes) :
    syracuseStep^[19] n < n := by sorry
