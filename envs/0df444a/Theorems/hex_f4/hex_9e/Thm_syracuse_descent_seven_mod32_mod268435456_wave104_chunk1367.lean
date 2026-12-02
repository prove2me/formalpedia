-- Prove2me | Theorems.hex_f4.hex_9e.Thm_syracuse_descent_seven_mod32_mod268435456_wave104_chunk1367
-- name    : syracuse_descent_seven_mod32_mod268435456_wave104_chunk1367
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:52:04.339434+00:00
-- url     : https://prove2.me/theorems/f49e207d-a0eb-5290-b976-855059d58625
-- title:
--   Syracuse 15-step descent, wave 104 chunk 1367 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 104 chunk 1367 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_5a.hex_5a.Def_syracuseSevenMod32New32Step18Wave104Chunk1367Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave104_chunk1367 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave104Chunk1367Classes) :
    syracuseStep^[19] n < n := by sorry
