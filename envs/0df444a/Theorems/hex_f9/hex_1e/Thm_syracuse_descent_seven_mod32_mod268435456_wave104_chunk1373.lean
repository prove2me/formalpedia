-- Prove2me | Theorems.hex_f9.hex_1e.Thm_syracuse_descent_seven_mod32_mod268435456_wave104_chunk1373
-- name    : syracuse_descent_seven_mod32_mod268435456_wave104_chunk1373
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:52:06.313443+00:00
-- url     : https://prove2.me/theorems/f91e84a6-ba50-55c4-8c39-6c184b19e7f4
-- title:
--   Syracuse 15-step descent, wave 104 chunk 1373 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 104 chunk 1373 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c7.hex_cc.Def_syracuseSevenMod32New32Step18Wave104Chunk1373Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave104_chunk1373 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave104Chunk1373Classes) :
    syracuseStep^[19] n < n := by sorry
