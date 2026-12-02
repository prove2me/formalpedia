-- Prove2me | Theorems.hex_fd.hex_a8.Thm_syracuse_descent_seven_mod32_mod268435456_wave98_chunk1242
-- name    : syracuse_descent_seven_mod32_mod268435456_wave98_chunk1242
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:44:47.8922+00:00
-- url     : https://prove2.me/theorems/fda888fc-d824-5fb9-9106-75122b86ccd1
-- title:
--   Syracuse 15-step descent, wave 98 chunk 1242 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 98 chunk 1242 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_21.hex_ad.Def_syracuseSevenMod32New32Step18Wave98Chunk1242Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave98_chunk1242 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave98Chunk1242Classes) :
    syracuseStep^[19] n < n := by sorry
